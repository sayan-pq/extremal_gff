module
public import ZeroAverageGFF.LatticeCovariance
public import ZeroAverageGFF.TestDensity
public import ZeroAverageGFF.DiagonalRate
public import ZeroAverageGFF.HeatSemigroup
public import ZeroAverageGFF.LatticeGreenExpansion
public import ZeroAverageGFF.TorusDecay
public import ZeroAverageGFF.BoundaryVarianceRate
public import ZeroAverageGFF.CountMoments

@[expose] public section

namespace ZeroAverageGFF

theorem theorem22_of_cited_inputs (decay : Lemma24) (boundary : Lemma27)
    (coupling : Lemma28) (lattice : Equation5) : Theorem22 :=
  theorem22_of_lattice_coupling_diagonal lattice_gff_exists lattice coupling
    (diagonalRate_of_green decay lemma_2_6 boundary)

theorem theorem22_of_remaining_cited_inputs (boundary : Lemma27)
    (coupling : Lemma28) (lattice : Equation5) : Theorem22 :=
  theorem22_of_cited_inputs lemma_2_4 boundary coupling lattice

theorem theorem22_of_coupling_and_lattice (coupling : Lemma28) (lattice : Equation5) : Theorem22 :=
  theorem22_of_remaining_cited_inputs lemma_2_7 coupling lattice

theorem theorem22_of_equation5 (lattice : Equation5) : Theorem22 :=
  theorem22_of_coupling_and_lattice lemma_2_8 lattice

theorem corollary23_of_equation5 (lattice : Equation5) : Corollary23 :=
  corollary23_of_theorem22 (theorem22_of_equation5 lattice) eventuallyPositiveScale voidContinuity

theorem lemma_4_1 : Lemma41 :=
  lemma_4_1_of_diagonal (diagonalRate_of_green lemma_2_4 lemma_2_6 lemma_2_7)

theorem lemma_3_1 : Lemma31 :=
  lemma_3_1_of_inputs lemma_2_8 (diagonalRate_of_green lemma_2_4 lemma_2_6 lemma_2_7) equation5

theorem theorem_2_2 : Theorem22 := theorem22_of_equation5 equation5

theorem corollary_2_3 : Corollary23 := corollary23_of_equation5 equation5

end ZeroAverageGFF
