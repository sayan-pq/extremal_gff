module
public import ZeroAverageGFF.VagueMetric
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Separation by vague test functions -/

@[expose] public section
noncomputable section
open MeasureTheory Topology Set
open scoped CompactlySupported

namespace ZeroAverageGFF

theorem PointMeasure.ext_eval {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : PointMeasure X} (h : ∀ g : C_c(X, ℝ), μ.eval g = ν.eval g) : μ = ν := by
  cases μ with
  | mk μ hm hc =>
    cases ν with
    | mk ν hn hd =>
      have : IsLocallyFiniteMeasure μ := hm
      have : IsLocallyFiniteMeasure ν := hn
      have he : μ = ν := Measure.ext_of_integral_eq_on_compactlySupported h
      cases he
      rfl

theorem PointMeasure.ext_eval_nonneg {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : PointMeasure X}
    (h : ∀ g : C_c(X, ℝ), (∀ x, 0 ≤ g x) → μ.eval g = ν.eval g) : μ = ν := by
  have : IsLocallyFiniteMeasure μ.μ := μ.locallyFinite
  have : IsLocallyFiniteMeasure ν.μ := ν.locallyFinite
  apply PointMeasure.ext_eval
  intro g
  let p := g ⊔ 0
  let q := -g ⊔ 0
  have hp (x : X) : 0 ≤ p x := le_max_right _ _
  have hq (x : X) : 0 ≤ q x := le_max_right _ _
  have hg : (g : X → ℝ) = fun x => p x - q x := by
    funext x
    change g x = max (g x) 0 - max (-g x) 0
    rcases le_total (g x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  have hi (p : C_c(X, ℝ)) (m : Measure X) [IsLocallyFiniteMeasure m] :
      Integrable p m := p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport'
  change (∫ x, g x ∂μ.μ) = ∫ x, g x ∂ν.μ
  rw [hg, integral_sub (hi p μ.μ) (hi q μ.μ), integral_sub (hi p ν.μ) (hi q ν.μ)]
  exact congrArg₂ (· - ·) (h p hp) (h q hq)

end ZeroAverageGFF

namespace ZeroAverageGFF

theorem box_height_exhaustion :
    (⋃ n : ℕ, Ici ((-(n : ℝ)) : WithTop ℝ)) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨a, ha⟩ := exists_lt z
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  exact mem_iUnion.mpr ⟨n, mem_Ici.mpr ((WithTop.coe_le_coe.mpr (by linarith)).trans
    ((hb ▸ ha).le))⟩

instance : SigmaCompactSpace (WithTop ℝ) where
  isSigmaCompact_univ :=
    ⟨fun n => Ici ((-(n : ℝ)) : WithTop ℝ),
      fun n => by change IsCompact (Ici ((-(n : ℝ)) : WithTop ℝ)); rw [← Icc_top]; exact isCompact_Icc, box_height_exhaustion⟩

theorem box_eval_nonneg_injective (d : ℕ) :
    Function.Injective (fun (ν : BoxProcess d)
      (g : {g : Test d // ∀ x, 0 ≤ g x}) => ν.eval g.1) := by
  intro μ ν h
  apply PointMeasure.ext_eval_nonneg
  intro g hg
  exact congrFun h ⟨g, hg⟩

/-- Nonnegative compactly supported tests already induce the vague topology. -/
theorem nonnegative_tests_inducing (d : ℕ) :
    IsInducing (fun (ν : BoxProcess d) (g : {g : Test d // ∀ x, 0 ≤ g x}) => ν.eval g.1) := by
  let F := fun (ν : BoxProcess d) (g : {g : Test d // ∀ x, 0 ≤ g x}) => ν.eval g.1
  have hF : Continuous F := continuous_pi fun g => PointMeasure.continuous_eval g.1
  let t := TopologicalSpace.induced F inferInstance
  refine @IsInducing.mk _ _ PointMeasure.instTopologicalSpace inferInstance F ?_
  change _ = t
  apply le_antisymm
  · exact continuous_iff_le_induced.mp hF
  · apply continuous_id_iff_le.mp
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro g
    let p := g ⊔ 0
    let q := -g ⊔ 0
    have hp (x : BoxE d) : 0 ≤ p x := le_max_right _ _
    have hq (x : BoxE d) : 0 ≤ q x := le_max_right _ _
    have he (ν : BoxProcess d) : ν.eval g = F ν ⟨p, hp⟩ - F ν ⟨q, hq⟩ := by
      have : IsLocallyFiniteMeasure ν.μ := ν.locallyFinite
      have hg : (g : BoxE d → ℝ) = fun x => p x - q x := by
        funext x
        change g x = max (g x) 0 - max (-g x) 0
        rcases le_total (g x) 0 with hx | hx
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
      change (∫ x, g x ∂ν.μ) = _
      rw [hg]
      exact integral_sub (p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport')
        (q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport')
    change Continuous[t, _] (fun ν => ν.eval g)
    simp_rw [he]
    have hc : Continuous[t, _] F := continuous_induced_dom
    exact ((continuous_apply ⟨p, hp⟩).comp hc).sub
      ((continuous_apply ⟨q, hq⟩).comp hc)

end ZeroAverageGFF
