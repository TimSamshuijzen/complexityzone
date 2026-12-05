import ZetaSieve.Zeta
import ZetaSieve.Eta
import ZetaSieve.Congruence

/-!
# Audit: no `sorry` and no extra axioms

This file proves nothing.  When it is compiled it inspects every declaration of the project
and stops the build with an error unless both of the following hold.

* No declaration contains a `sorry`, and no theorem depends on one.
* The project uses no axioms other than Lean's three standard ones (`propext`,
  `Classical.choice`, `Quot.sound`).  In particular there is no `native_decide`.

It then prints the numbers.
-/

open Lean Elab Command

namespace ZetaSieveAudit

def isProject (n : Name) : Bool := (`ZetaSieve).isPrefixOf n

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

end ZetaSieveAudit

open ZetaSieveAudit in
run_cmd do
  let env ← getEnv
  let names : Array Name :=
    env.constants.fold (fun acc n _ => if isProject n then acc.push n else acc) #[]
  let isThm (n : Name) : Bool :=
    !n.isInternal && (match env.find? n with | some (.thmInfo _) => true | _ => false)
  -- equation lemmas that Lean generates for the definitions (`S.eq_1`, `prm.eq_def`,
  -- `S.match_1.congr_eq_1`, ...)
  let isEqn (n : Name) : Bool := match n with
    | .str _ s => s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
        (s.startsWith "congr_eq_" && (s.drop 9).all Char.isDigit)
    | _ => false
  let thms := names.filter fun n => isThm n && !isEqn n
  -- 1. no declaration depends on a `sorry`
  let (flags, _) := Id.run ((names.mapM (reachesSorry env)).run {})
  let withSorry := (((names.zip flags).filter (·.2)).map (·.1)).qsort Name.lt
  unless withSorry.isEmpty do
    throwError "declarations that contain or depend on a sorry: {withSorry}"
  -- 2. the axioms (starting from the declarations written in the source files; names that
  --    the compiler generates for executable code are not part of any proof)
  let roots := names.filter fun n => !n.isInternal
  let (_, st) := Id.run ((roots.forM (collectAx env)).run {})
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := st.axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do
    throwError "unexpected axioms: {bad}"
  logInfo m!"AUDIT: {thms.size} theorems, all proved without sorry. \
    Axioms used by the whole project: {st.axioms.qsort Name.lt}"

#print axioms ZetaSieve.S_eq
#print axioms ZetaSieve.riemannZeta_eq_sieve
#print axioms ZetaSieve.zeta_sieve_hasSum
#print axioms ZetaSieve.dirichletEta_eq_sieve''
#print axioms ZetaSieve.not_summable_eta_sieve_zero
#print axioms ZetaSieve.card_wheel_eq_prod
#print axioms ZetaSieve.prime_modEq_wheel
