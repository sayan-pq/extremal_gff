module

import ZeroAverageGFF

/-! Run with `lake env lean scripts/Audit.lean`. The goals are propositions.
The axiom reports below cover the statements, reductions and their dependencies. -/

open ZeroAverageGFF

#check Theorem22
#check Corollary23
#check Lemma31
#check Lemma41
#check theorem22_of_comparison
#check corollary23_of_theorem22

#print axioms Theorem22
#print axioms Corollary23
#print axioms continuous_eta
#print axioms lemma41_of_estimates
#print axioms lemma31_of_comparison
#print axioms project_limit
#print axioms theorem22_of_comparison
#print axioms poisson_noExceedance
#print axioms corollary23_of_theorem22
