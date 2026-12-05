import Lean

/-!
# Export of the code, the tactic states and the hovers for the web page

`../index.html` (tab "lean") shows the Lean files with the information that Lean computes
while it checks them: the goals before and after every tactic, the type of every identifier,
and the messages.  This program elaborates the files again, exactly as `lake build` does, and
writes that information to a JSON file.  It proves nothing; the proofs are checked by
`lake build`.

Usage, in the build folder (after `lake build`):

```
lake env lean --run tools/ExtractInfo.lean out/Basic.json ZetaSieve/Basic.lean
```

The page reads `../../lean-info/<File>.json`, one JSON file for each Lean file. Give one Lean
file per run: each file imports Mathlib again, and that memory is not released (all the files
in one run need more than 7 GB). See `../README.md`, section "The web page".

Positions are `[line, column]`, with lines from 1 and columns in Unicode code points from 0.
All strings (goals, hovers) are stored once, in `strings`, and referred to by their index.
-/

open Lean Elab Meta

namespace ExtractInfo

structure St where
  strings : Array String := #[]
  index : Std.HashMap String Nat := {}
  constHover : Std.HashMap Name Nat := {}

abbrev M := StateRefT St IO

def intern (s : String) : M Nat := do
  let st ← get
  if let some i := st.index[s]? then return i
  set { st with strings := st.strings.push s, index := st.index.insert s st.strings.size }
  return st.strings.size

def width : Nat := 100

def posJson (fm : FileMap) (p : String.Pos.Raw) : List Json :=
  let q := fm.toPosition p
  [toJson q.line, toJson q.column]

/-- The goals, printed as in Lean's infoview. -/
def ppGoals (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (Array String) :=
  ({ ctx with mctx := mctx }).runMetaM {} do
    let mut out := #[]
    for g in goals do
      out := out.push ((← ppGoal g).pretty width)
    return out

/-- The hover text of an identifier: the signature and the documentation of a constant, or the
type of a local variable. -/
def hoverOf (ctx : ContextInfo) (ti : TermInfo) : M (Option Nat) := do
  match ti.expr.getAppFn with
  | .const n _ =>
    if let some i := (← get).constHover[n]? then return some i
    let sig ← ctx.runMetaM ti.lctx do
      return (← PrettyPrinter.ppSignature n).fmt.pretty width
    let text := match ← findDocString? ctx.env n with
      | some d => sig ++ "\n\n" ++ toString d.trimAscii
      | none => sig
    let i ← intern text
    modify fun st => { st with constHover := st.constHover.insert n i }
    return some i
  | .fvar id =>
    let text ← ctx.runMetaM ti.lctx do
      let t ← instantiateMVars (← inferType (.fvar id))
      let name := match ti.lctx.find? id with
        | some d => d.userName.eraseMacroScopes.toString
        | none => "_"
      return s!"{name} : {(← ppExpr t).pretty width}"
    return some (← intern text)
  | _ => return none

def processFile (path : String) : M Json := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let opts := Options.empty.setBool `Elab.async false
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let fm := inputCtx.fileMap
  let mut nodes : Array (ContextInfo × Info) := #[]
  for t in s.commandState.infoState.trees.toArray do
    nodes := t.foldInfo (fun ctx i acc => acc.push (ctx, i)) nodes
  let mut tactics : Array Json := #[]
  let mut hovers : Array Json := #[]
  let mut seenTac : Std.HashSet (Nat × Nat) := {}
  let mut seenHover : Std.HashSet (Nat × Nat) := {}
  for (ctx, info) in nodes do
    match info with
    | .ofTacticInfo ti =>
      let some r := ti.stx.getRange? (canonicalOnly := true) | continue
      if seenTac.contains (r.start.byteIdx, r.stop.byteIdx) then continue
      seenTac := seenTac.insert (r.start.byteIdx, r.stop.byteIdx)
      let before ← ppGoals ctx ti.mctxBefore ti.goalsBefore
      let after ← ppGoals ctx ti.mctxAfter ti.goalsAfter
      let before ← before.mapM fun g => return toJson (← intern g)
      let after ← after.mapM fun g => return toJson (← intern g)
      tactics := tactics.push <| Json.arr <|
        (posJson fm r.start ++ posJson fm r.stop ++ [Json.arr before, Json.arr after]).toArray
    | .ofTermInfo ti =>
      unless ti.stx.isIdent do continue
      let some r := ti.stx.getRange? (canonicalOnly := true) | continue
      if seenHover.contains (r.start.byteIdx, r.stop.byteIdx) then continue
      let some h ← hoverOf ctx ti | continue
      seenHover := seenHover.insert (r.start.byteIdx, r.stop.byteIdx)
      let kind := if ti.expr.getAppFn.isConst then "c" else "v"
      hovers := hovers.push <| Json.arr <|
        (posJson fm r.start ++ posJson fm r.stop ++ [toJson h, toJson kind]).toArray
    | _ => pure ()
  let mut msgs : Array Json := #[]
  for m in s.commandState.messages.toList do
    let text ← m.data.toString
    -- the frontend reports every finished proof; `lake build` does not show these
    if text == "Goals accomplished!" then continue
    let endPos := m.endPos.getD m.pos
    let sev := match m.severity with
      | .information => "info"
      | .warning => "warning"
      | .error => "error"
    msgs := msgs.push <| Json.arr #[toJson m.pos.line, toJson m.pos.column,
      toJson endPos.line, toJson endPos.column, toJson sev, toJson text]
  IO.eprintln s!"{path}: {tactics.size} tactic states, {hovers.size} hovers, {msgs.size} messages"
  return Json.mkObj [
    ("path", toJson path),
    ("source", toJson input),
    ("tactics", Json.arr tactics),
    ("hovers", Json.arr hovers),
    ("messages", Json.arr msgs)]

end ExtractInfo

-- `unsafe` because `enableInitializersExecution` is: Mathlib's initializers must run when its
-- modules are imported.  This program is not part of the proofs.
open ExtractInfo in
unsafe def main (args : List String) : IO UInt32 := do
  let out :: files := args
    | IO.eprintln "usage: lean --run ExtractInfo.lean <out.json> <file.lean> ..."; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (jsons, st) ← (files.mapM processFile).run {}
  let json := Json.mkObj [
    ("lean", toJson Lean.versionString),
    ("files", toJson jsons),
    ("strings", toJson st.strings)]
  IO.FS.writeFile out json.compress
  return 0
