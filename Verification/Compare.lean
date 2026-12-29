import Verification.Challenge
import ZeroAverageGFF
import Lean.Util.CollectAxioms

open Lean Meta Elab Command

run_cmd liftTermElabM do
  for (actual, expected) in [
      (`ZeroAverageGFF.theorem_2_2, `GFFChallenge.Theorem22),
      (`ZeroAverageGFF.corollary_2_3, `GFFChallenge.Corollary23)] do
    let .thmInfo proof ← getConstInfo actual
      | throwError "{actual} is not a theorem"
    unless ← withTransparency .all (isDefEq proof.type (mkConst expected)) do
      throwError "{actual} differs from {expected}"
    for axiomName in ← collectAxioms actual do
      unless axiomName ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError "{actual} uses unapproved axiom {axiomName}"
    logInfo m!"{actual}: statement and axioms verified"
