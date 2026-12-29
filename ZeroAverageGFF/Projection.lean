module

public import ZeroAverageGFF.Comparison
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Topology.Maps.Proper.Basic

/-! # The continuous projection h of §3 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology CompactlySupported

namespace ZeroAverageGFF

variable {d : ℕ} {n : ℕ+}

/-- The spatial domain is compact, and projection leaves height unchanged. -/
theorem proper_project : IsProperMap (project (d := d)) := by
  have hc : Continuous (fun u : Cube d => (fun i => ((u i : ℝ) : UnitAddCircle))) :=
    continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtypeVal.comp (continuous_apply i))
  exact hc.isProperMap.prodMap isProperMap_id

def projectPoints (ν : BoxProcess d) : PointMeasure (E d) where
  μ := ν.μ.map project
  locallyFinite := by
    have : IsLocallyFiniteMeasure ν.μ := ν.locallyFinite
    constructor
    intro p
    obtain ⟨a, ha⟩ := exists_lt p.2
    refine ⟨Set.univ ×ˢ Set.Ici a, prod_mem_nhds Filter.univ_mem (Ici_mem_nhds ha), ?_⟩
    rw [Measure.map_apply proper_project.continuous.measurable
      (MeasurableSet.univ.prod measurableSet_Ici)]
    rw [← Set.Icc_top]
    exact (proper_project.isCompact_preimage (isCompact_univ.prod isCompact_Icc)).measure_lt_top
  counting := by
    obtain ⟨ι, hι, x, hx⟩ := ν.counting
    refine ⟨ι, hι, project ∘ x, ?_⟩
    rw [hx, Measure.map_sum proper_project.continuous.measurable.aemeasurable]
    simp only [Measure.map_dirac, Function.comp_apply]

/-- Pullbacks of compactly supported continuous tests are again such tests. -/
def projectMap (d : ℕ) : CocompactMap (BoxE d) (E d) where
  toFun := project
  continuous_toFun := proper_project.continuous
  cocompact_tendsto' := by
    intro s hs
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp hs
    exact mem_cocompact.mpr ⟨project ⁻¹' K, proper_project.isCompact_preimage hK,
      Set.preimage_mono hsub⟩

theorem continuous_projectPoints : Continuous (projectPoints (d := d)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  change Continuous (fun ν : BoxProcess d => ∫ x, f x ∂(ν.μ.map project))
  have h : (fun ν : BoxProcess d => ∫ x, f x ∂(ν.μ.map project)) =
      (fun ν : BoxProcess d => ν.eval (f.comp (projectMap d))) := by
    funext ν
    exact integral_map proper_project.continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  rw [h]
  have he : Continuous (fun ν : BoxProcess d => ν.eval) := continuous_induced_dom
  exact (continuous_apply (f.comp (projectMap d))).comp he

theorem projectPoints_etaTilde (ψ : Torus d n → ℝ) :
    projectPoints (etaTilde ψ) = eta ψ := by
  have ext : ∀ μ ν : PointMeasure (E d), μ.μ = ν.μ → μ = ν := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    cases h
    rfl
  apply ext
  change Measure.map project (∑ x, Measure.dirac (cubePosition x, (mark d n (ψ x) : WithTop ℝ))) = _
  rw [Measure.map_finset_sum proper_project.continuous.measurable.aemeasurable]
  simp only [Measure.map_dirac, project_position]
  rfl

/-- The continuous mapping theorem at the level of laws. -/
theorem project_limit (P : TorusLaws d) (η : ProbabilityMeasure (BoxProcess d))
    (h : Tendsto (fun n => (P n).map etaTilde) atTop (𝓝 η)) :
    Tendsto (fun n => (P n).map eta) atTop (𝓝 (η.map projectPoints)) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_projectPoints
  apply hmap.congr'
  filter_upwards with n
  apply Subtype.ext
  change Measure.map projectPoints (Measure.map etaTilde (P n : Measure (Torus d n → ℝ))) =
    Measure.map eta (P n : Measure (Torus d n → ℝ))
  rw [Measure.map_map continuous_projectPoints.measurable continuous_etaTilde.measurable]
  exact congrArg (fun f => Measure.map f (P n : Measure (Torus d n → ℝ))) (funext projectPoints_etaTilde)

end ZeroAverageGFF
