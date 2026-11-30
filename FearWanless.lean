import FearWanless.Classification
import FearWanless.Cyclotomy
import FearWanless.Residual
import Lean.Util.CollectAxioms

/-! The default build checks every public declaration in the project namespace
and reports the axioms of the classification theorem. -/

run_cmd
  let env ← Lean.getEnv
  let check : Lean.CollectAxioms.M Unit := do
    for (name, _) in env.constants.toList do
      if `FearWanless |>.isPrefixOf name then
        Lean.CollectAxioms.collect name
  let (_, result) := (check.run env).run {}
  for ax in result.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom in the Fear–Wanless certificate: {ax}"

#print axioms FearWanless.classification
