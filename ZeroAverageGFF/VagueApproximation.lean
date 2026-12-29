module
public import ZeroAverageGFF.VagueExt

/-! # Uniform approximation of vague tests with a common cutoff -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ}

theorem eval_error_le (ν : BoxProcess d) (f g cutoff : Test d) {δ : ℝ}
    (h : ∀ x, |f x - g x| ≤ δ * cutoff x) :
    |ν.eval f - ν.eval g| ≤ δ * ν.eval cutoff := by
  have : IsLocallyFiniteMeasure ν.μ := ν.locallyFinite
  have hi (k : Test d) : Integrable k ν.μ :=
    k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport'
  unfold PointMeasure.eval
  rw [← integral_sub (hi f) (hi g), ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono ((hi f).sub (hi g)).norm
    ((hi cutoff).const_mul δ) (fun x => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using h x))

/-- The cutoff is a member of the test family. Its convergent evaluations
bound the error of approximating a test on a fixed compact region. -/
theorem tendsto_eval_of_approximation {ι : Type} {l : Filter ι} {u : ι → BoxProcess d}
    {ν : BoxProcess d} (h : ℕ → Test d) (f : Test d) (j : ℕ)
    (ha : ∀ δ > (0 : ℝ), ∃ k : ℕ, ∀ x, |f x - h k x| ≤ δ * h j x)
    (ht : ∀ k, Tendsto (fun i => (u i).eval (h k)) l (𝓝 (ν.eval (h k)))) :
    Tendsto (fun i => (u i).eval f) l (𝓝 (ν.eval f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := |ν.eval (h j)| + 1
  have hM : 0 < M := by unfold M; positivity
  let δ := ε / (4 * M)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := ha δ hδ
  have hm : ν.eval (h j) < M := by unfold M; linarith [le_abs_self (ν.eval (h j))]
  filter_upwards [(ht j).eventually_lt_const hm,
    Metric.tendsto_nhds.mp (ht k) (ε / 2) (half_pos hε)] with i hi hik
  have h₁ := (eval_error_le (u i) f (h k) (h j) hk).trans
    (mul_le_mul_of_nonneg_left hi.le hδ.le)
  have h₂ := (eval_error_le ν f (h k) (h j) hk).trans
    (mul_le_mul_of_nonneg_left hm.le hδ.le)
  have he : δ * M = ε / 4 := by unfold δ; field_simp
  rw [Real.dist_eq] at hik ⊢
  have hab := abs_add_le ((u i).eval f - (u i).eval (h k))
    ((u i).eval (h k) - ν.eval (h k) + (ν.eval (h k) - ν.eval f))
  have hbc := abs_add_le ((u i).eval (h k) - ν.eval (h k)) (ν.eval (h k) - ν.eval f)
  rw [abs_sub_comm (ν.eval (h k))] at hbc
  have e : (u i).eval f - ν.eval f = (u i).eval f - (u i).eval (h k) +
      ((u i).eval (h k) - ν.eval (h k) + (ν.eval (h k) - ν.eval f)) := by ring
  rw [e]
  linarith


/-- A family with the cutoff approximation property embeds point measures
into its product of test coordinates. -/
theorem eval_embedding_of_approximation (h : ℕ → Test d)
    (ha : ∀ f : Test d, (∀ x, 0 ≤ f x) →
      ∃ j : ℕ, ∀ δ > (0 : ℝ), ∃ k : ℕ, ∀ x, |f x - h k x| ≤ δ * h j x) :
    IsEmbedding (fun (μ : BoxProcess d) i => μ.eval (h i)) := by
  let F := fun (μ : BoxProcess d) i => μ.eval (h i)
  have hF : Continuous F := continuous_pi fun i => PointMeasure.continuous_eval (h i)
  have hinj : Function.Injective F := by
    intro μ ν he
    apply PointMeasure.ext_eval_nonneg
    intro f hf
    obtain ⟨j, hj⟩ := ha f hf
    have hc := tendsto_eval_of_approximation (l := Filter.atTop (α := ℕ))
      (u := fun _ => μ) (ν := ν) h f j hj (fun k =>
        by rw [← show μ.eval (h k) = ν.eval (h k) from congrFun he k]; exact tendsto_const_nhds)
    exact tendsto_nhds_unique tendsto_const_nhds hc
  refine ⟨?_, hinj⟩
  let t := TopologicalSpace.induced F inferInstance
  refine @IsInducing.mk _ _ PointMeasure.instTopologicalSpace inferInstance F ?_
  change _ = t
  apply le_antisymm (continuous_iff_le_induced.mp hF)
  apply continuous_id_iff_le.mp
  apply (@IsInducing.continuous_iff _ _ _ id _ PointMeasure.instTopologicalSpace t _
    (nonnegative_tests_inducing d)).mpr
  apply continuous_pi
  intro f
  obtain ⟨j, hj⟩ := ha f.1 f.2
  apply continuous_iff_continuousAt.mpr
  intro ν
  exact tendsto_eval_of_approximation h f.1 j hj (fun k =>
    ((continuous_apply k).comp (show Continuous[t, _] F from continuous_induced_dom)).continuousAt)

/-- A countable family satisfying the cutoff approximation property suffices
for the exact metric used in Lemma 3.1. -/
theorem metrizesVague_of_approximation (h : ℕ → Test d) (ht : ∀ i, IsTest (h i))
    (ha : ∀ f : Test d, (∀ x, 0 ≤ f x) →
      ∃ j : ℕ, ∀ δ > (0 : ℝ), ∃ k : ℕ, ∀ x, |f x - h k x| ≤ δ * h j x) :
    MetrizesVague h :=
  metrizesVague_of_coordinates h ht (eval_embedding_of_approximation h ha).injective
    (eval_embedding_of_approximation h ha).isInducing

end ZeroAverageGFF
