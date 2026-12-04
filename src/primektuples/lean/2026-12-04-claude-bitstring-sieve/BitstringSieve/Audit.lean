import BitstringSieve.Main

/-!
# Audit: which results depend on a `sorry`

This file proves nothing.  When it is compiled it inspects every declaration of the project
and stops the build with an error unless all of the following hold.

* Exactly three declarations contain a `sorry`: `eliminator_mean_half`, `window_supply` and
  `hardy_littlewood_asymptotic`.
* Exactly three more theorems depend on one of them: `infinitely_many_prime_tuples`,
  `twin_prime_conjecture` and `twin_prime_asymptotic`.
* The project uses no axioms other than Lean's three standard ones (`propext`,
  `Classical.choice`, `Quot.sound`) and, for the six theorems above, `sorryAx`.  In
  particular there is no `native_decide`.

It then prints the numbers.
-/

open Lean Elab Command

namespace SieveAudit

def isProject (n : Name) : Bool := (`BitstringSieve).isPrefixOf n

def valueOf (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def usedConstants (ci : ConstantInfo) : Array Name :=
  match valueOf ci with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

/-- Does the declaration contain a `sorry` itself? -/
def containsSorry (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci => (usedConstants ci).contains ``sorryAx
  | none => false

/-- Does the declaration depend on a `sorry`, directly or through other declarations of the
project?  (Mathlib contains no `sorry`, so only project declarations need to be followed.) -/
partial def reachesSorry (env : Environment) (n : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if n == ``sorryAx then return true
  if !isProject n then return false
  if let some b := (← get)[n]? then return b
  modify fun m => m.insert n false
  let some ci := env.find? n | return false
  let mut res := false
  for c in usedConstants ci do
    if ← reachesSorry env c then res := true
  modify fun m => m.insert n res
  return res

structure AxState where
  visited : NameSet := {}
  axioms : Array Name := #[]

/-- Collect every axiom that the declaration depends on (through Mathlib as well). -/
partial def collectAx (env : Environment) (c : Name) : StateM AxState Unit := do
  if (← get).visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let collectExpr (e : Expr) : StateM AxState Unit := e.getUsedConstants.forM (collectAx env)
  match env.find? c with
  | some (.axiomInfo _) => modify fun s => { s with axioms := s.axioms.push c }
  | some (.defnInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => collectExpr v.type
  | some (.recInfo v) => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (collectAx env)
  | none => pure ()

end SieveAudit

open SieveAudit in
run_cmd do
  let env ← getEnv
  let names : Array Name :=
    env.constants.fold (fun acc n _ => if isProject n then acc.push n else acc) #[]
  let isThm (n : Name) : Bool :=
    !n.isInternal && (match env.find? n with | some (.thmInfo _) => true | _ => false)
  let thms := names.filter isThm
  -- 1. the declarations that contain a `sorry`
  let direct := (names.filter (containsSorry env)).qsort Name.lt
  let expectedDirect : Array Name := (#[
    `BitstringSieve.eliminator_mean_half,
    `BitstringSieve.window_supply,
    `BitstringSieve.hardy_littlewood_asymptotic] : Array Name).qsort Name.lt
  unless direct == expectedDirect do
    throwError "unexpected set of declarations with a sorry: {direct}"
  -- 2. the theorems that depend on a `sorry`
  let (flags, _) := Id.run ((thms.mapM (reachesSorry env)).run {})
  let dependent := (((thms.zip flags).filter (·.2)).map (·.1)).qsort Name.lt
  let expectedDependent : Array Name := (#[
    `BitstringSieve.eliminator_mean_half,
    `BitstringSieve.window_supply,
    `BitstringSieve.hardy_littlewood_asymptotic,
    `BitstringSieve.infinitely_many_prime_tuples,
    `BitstringSieve.twin_prime_conjecture,
    `BitstringSieve.twin_prime_asymptotic] : Array Name).qsort Name.lt
  unless dependent == expectedDependent do
    throwError "unexpected set of theorems that depend on a sorry: {dependent}"
  -- 3. the axioms (starting from the declarations written in the source files; names that
  --    the compiler generates for executable code are not part of any proof)
  let roots := names.filter fun n => !n.isInternal
  let (_, st) := Id.run ((roots.forM (collectAx env)).run {})
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]
  let bad := st.axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do
    throwError "unexpected axioms: {bad}"
  logInfo m!"AUDIT: {thms.size} theorems; {thms.size - dependent.size} proved without sorry; \
    {direct.size} contain a sorry; {dependent.size - direct.size} more depend on a sorry. \
    Axioms used by the whole project: {st.axioms.qsort Name.lt}"

#print axioms BitstringSieve.sieve_correct
#print axioms BitstringSieve.candidateCount_primorial
#print axioms BitstringSieve.twin_constant_limit
#print axioms BitstringSieve.expectedCount_tendsto_atTop
#print axioms BitstringSieve.rowElims_ratio_tendsto
#print axioms BitstringSieve.windowSupply_iff
#print axioms BitstringSieve.infinitely_many_prime_tuples
#print axioms BitstringSieve.twin_prime_conjecture
#print axioms BitstringSieve.twin_prime_asymptotic
