module

public import ZeroAverageGFF.TestEstimate
public import ZeroAverageGFF.Slutsky

/-! # The Poisson law under the cube-to-torus projection -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ZeroAverageGFF

theorem projectIntensity (d : ℕ) : (boxIntensity d).map project = intensity d := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, restrict_Ioc_eq_restrict_Icc] at h
  have h₁ : MeasurePreserving (fun u : unitInterval => ((u : ℝ) : UnitAddCircle)) :=
    h.comp unitInterval.measurePreserving_subtypeVal
  have h₂ : MeasurePreserving (fun (u : Cube d) i => ((u i : ℝ) : UnitAddCircle)) :=
    volume_preserving_pi (fun _ => h₁)
  have hm : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  have hprod := Measure.map_prod_map (volume : Measure (Cube d)) heightIntensity
    h₂.measurable (measurable_id (α := WithTop ℝ))
  rw [h₂.map_eq, Measure.map_id] at hprod
  exact hprod.symm

/-- Pull back the disjoint Borel sets in the Poisson count formula. -/
theorem projectPoisson_of_measurable_counts
    (hmeas : ∀ (d : ℕ) (A : Set (E d)), MeasurableSet A →
      Measurable (fun ν : PointMeasure (E d) => ν.μ A)) : ProjectPoisson := by
  intro d η hη k A hA hfin hd m
  let B := fun i => project ⁻¹' A i
  have hp := (proper_project (d := d)).continuous.measurable
  have hB (i) : MeasurableSet (B i) := hp (hA i)
  have he (i) : intensity d (A i) = boxIntensity d (B i) := by
    rw [← projectIntensity d, Measure.map_apply hp (hA i)]
  have hb : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hij => (hd hij).preimage project
  have h := hη k B hB (fun i => he i ▸ hfin i) hb m
  let S : Set (PointMeasure (E d)) := {ν | ∀ i, ν.μ (A i) = (m i : ℝ≥0∞)}
  have hS : MeasurableSet S := by
    change MeasurableSet {ν : PointMeasure (E d) | ∀ i, ν.μ (A i) = (m i : ℝ≥0∞)}
    rw [show {ν : PointMeasure (E d) | ∀ i, ν.μ (A i) = (m i : ℝ≥0∞)} =
      ⋂ i, (fun ν : PointMeasure (E d) => ν.μ (A i)) ⁻¹' {(m i : ℝ≥0∞)} from
      Set.ext fun _ => by simp]
    exact MeasurableSet.iInter fun i => (hmeas d _ (hA i)) (measurableSet_singleton _)
  have hpre : projectPoints ⁻¹' S = {ν | ∀ i, ν.μ (B i) = (m i : ℝ≥0∞)} := by
    ext ν
    change (∀ i, (ν.μ.map project) (A i) = (m i : ℝ≥0∞)) ↔ _
    exact forall_congr' fun i => by rw [Measure.map_apply hp (hA i)]
  change prob (η.map projectPoints) S = _
  rw [← prob_pullback η continuous_projectPoints.measurable hS, hpre, h]
  apply Finset.prod_congr rfl
  intro i _
  rw [measureReal_def, measureReal_def, he]

/-- Assemble the paper's proof with the outstanding inputs explicit. -/
theorem theorem22_of_paper_inputs (existsLaw : LatticeExistence) (lattice : Equation5)
    (coupling : Lemma28) (diagonal : DiagonalRate) (vague : VagueCriterion)
    (counts : ∀ (d : ℕ) (A : Set (E d)), MeasurableSet A →
      Measurable (fun ν : PointMeasure (E d) => ν.μ A)) : Theorem22 :=
  theorem22_of_comparison existsLaw lattice
    (lemma31_of_comparison coupling (lemma_4_1_of_diagonal diagonal) lattice testEstimate vague)
    slutskyStep (projectPoisson_of_measurable_counts counts)

end ZeroAverageGFF
