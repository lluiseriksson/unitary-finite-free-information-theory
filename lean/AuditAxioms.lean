import Lean
import UnitaryFiniteFreeInfo

open Lean

def forbiddenAxioms : List Name :=
  [`sorryAx, `Classical.choice, `Lean.ofReduceBool, `Lean.trustCompiler]

def auditModule : MetaM Unit := do
  let env ← getEnv
  let mut count : Nat := 0
  let mut bad : List (Name × List Name) := []
  for (name, cinfo) in env.constants.toList do
    if name.toString.startsWith "UnitaryFiniteFreeInfo." then
      match cinfo with
      | ConstantInfo.thmInfo _ =>
        count := count + 1
        let axioms ← collectAxioms name
        let found := axioms.toList.filter (fun ax => forbiddenAxioms.contains ax)
        if !found.isEmpty then
          bad := (name, found) :: bad
      | _ => pure ()
  if bad.isEmpty then
    IO.println s!"LEAN_VERIFIED=true (theorems_audited={count}, zero_bad_axioms=true)"
  else
    IO.println s!"LEAN_VERIFIED=false (bad={bad})"
    throwError s!"Forbidden axioms found: {bad}"

#eval auditModule
