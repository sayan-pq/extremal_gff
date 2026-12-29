module
public import ZeroAverageGFF.MeshIntegration
public import ZeroAverageGFF.TestDensity
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # From Laplace tests to weak convergence -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported

namespace ZeroAverageGFF

/-- Weak convergence of pushforwards along a topological embedding implies
weak convergence of the original probability measures. -/
theorem probability_tendsto_of_embedding {X Y ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] {l : Filter ι} [l.IsCountablyGenerated]
    {e : X → Y} (he : IsEmbedding e) {P : ι → ProbabilityMeasure X}
    {Q : ProbabilityMeasure X}
    (h : Tendsto (fun i => (P i).map e) l (𝓝 (Q.map e))) :
    Tendsto P l (𝓝 Q) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  obtain ⟨K, hK, heK⟩ := he.isInducing.isClosed_iff.mp hF
  have hm (R : ProbabilityMeasure X) :
      (R.map e).toMeasure K = R.toMeasure F := by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply he.continuous.measurable hK.measurableSet, heK]
  simpa only [hm] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hK

private theorem integral_continuousMap_sub_le {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (P : ProbabilityMeasure X) (f g : C(X, ℝ)) :
    |(∫ x, f x ∂P.toMeasure) - (∫ x, g x ∂P.toMeasure)| ≤ ‖f-g‖ := by
  have hi (k : C(X, ℝ)) : Integrable k P.toMeasure :=
    (integrable_const ‖k‖).mono' k.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm k x)
  rw [← integral_sub (hi f) (hi g), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := P.toMeasure) (C := ‖f-g‖) ?_).trans_eq ?_
  · exact Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (f-g) x
  · simp

/-- On a compact space, convergence of integrals on a separating
subalgebra implies weak convergence. -/
theorem probability_tendsto_of_separating_subalgebra {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {P : ι → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (A : Subalgebra ℝ C(X, ℝ)) (hA : A.SeparatesPoints)
    (h : ∀ f ∈ A, Tendsto (fun i => ∫ x, f x ∂(P i).toMeasure) l
      (𝓝 (∫ x, f x ∂Q.toMeasure))) : Tendsto P l (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C(X, ℝ) := ⟨f, f.continuous⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨k,hk⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    A hA g (ε/3) hε'
  filter_upwards [Metric.tendsto_nhds.mp (h k k.2) (ε/3) hε'] with i hi
  rw [Real.dist_eq] at hi ⊢
  have h₁ := integral_continuousMap_sub_le (P i) k g
  have h₂ := integral_continuousMap_sub_le Q k g
  let a := ∫ x, f x ∂(P i).toMeasure
  let b := ∫ x, (k : C(X, ℝ)) x ∂(P i).toMeasure
  let c := ∫ x, (k : C(X, ℝ)) x ∂Q.toMeasure
  let e := ∫ x, f x ∂Q.toMeasure
  change |a-e| < ε
  change |b-a| ≤ ‖(k : C(X, ℝ))-g‖ at h₁
  change |c-e| ≤ ‖(k : C(X, ℝ))-g‖ at h₂
  change |b-c| < ε/3 at hi
  rw [abs_sub_comm b a] at h₁
  have ht := (abs_sub_le a b e).trans (add_le_add_right (abs_sub_le b c e) _)
  linarith only [ht,h₁,h₂,hi,hk]

private abbrev LaplaceCube := ℕ → unitInterval

private def laplaceCoordinates {d : ℕ} (h : ℕ → Test d)
    (hh : ∀ i, ∀ x, 0 ≤ h i x) (ν : BoxProcess d) : LaplaceCube := fun i =>
  ⟨Real.exp (-ν.eval (h i)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (hh i)))⟩

private theorem laplaceCoordinates_embedding {d : ℕ} (h : ℕ → Test d)
    (hh : ∀ i, ∀ x, 0 ≤ h i x)
    (he : IsEmbedding (fun (ν : BoxProcess d) i => ν.eval (h i))) :
    IsEmbedding (laplaceCoordinates h hh) := by
  have hexp : IsEmbedding Real.exp :=
    Real.exp_strictMono.isEmbedding_of_ordConnected (by rw [Real.range_exp]; infer_instance)
  have hneg : IsEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).isEmbedding
  apply (IsEmbedding.of_comp_iff (IsEmbedding.piMap
    (fun _ : ℕ => IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ Icc 0 1)))).mp
  exact (IsEmbedding.piMap (fun _ : ℕ => hexp.comp hneg)).comp he

private def laplaceProjection (i : ℕ) : C(LaplaceCube, ℝ) :=
  ⟨fun x => x i, continuous_subtypeVal.comp (continuous_apply i)⟩

private theorem laplaceProjection_separates :
    (Algebra.adjoin ℝ (range laplaceProjection)).SeparatesPoints := by
  intro x y hxy
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  exact ⟨laplaceProjection i, ⟨_, Algebra.subset_adjoin (mem_range_self i), rfl⟩,
    fun h => hi (Subtype.ext h)⟩

/-- Laplace convergence against all nonnegative compactly supported
continuous tests determines weak convergence of the point-process laws. -/
theorem box_weak_of_laplace {d : ℕ} {P : ℕ+ → ProbabilityMeasure (BoxProcess d)}
    {Q : ProbabilityMeasure (BoxProcess d)}
    (hlim : ∀ (f : Test d), (∀ x, 0 ≤ f x) →
      Tendsto (fun n => ∫ ν, Real.exp (-ν.eval f) ∂(P n).toMeasure) atTop
        (𝓝 (∫ ν, Real.exp (-ν.eval f) ∂Q.toMeasure))) :
    Tendsto P atTop (𝓝 Q) := by
  obtain ⟨h,hh,he⟩ := exists_vague_embedding d
  let e := laplaceCoordinates h (fun i => (hh i).1)
  have he' : IsEmbedding e := laplaceCoordinates_embedding _ _ he
  let _ : MeasurableSpace LaplaceCube := borel _
  let _ : BorelSpace LaplaceCube := ⟨rfl⟩
  apply probability_tendsto_of_embedding he'
  apply probability_tendsto_of_separating_subalgebra _ laplaceProjection_separates
  let S := range laplaceProjection
  have rep (g) (hg : g ∈ Submonoid.closure S) :
      ∃ f : Test d, (∀ x, 0 ≤ f x) ∧ ∀ ν, g (e ν) = Real.exp (-ν.eval f) := by
    induction hg using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      exact ⟨h i, (hh i).1, fun _ => rfl⟩
    | one =>
      exact ⟨0, fun x => by simp, fun ν => by simp [PointMeasure.eval]⟩
    | mul g k _ _ hg hk =>
      obtain ⟨f,hf,heq⟩ := hg
      obtain ⟨f',hf',heq'⟩ := hk
      refine ⟨f+f', fun x => add_nonneg (hf x) (hf' x), fun ν => ?_⟩
      let _ := ν.locallyFinite
      change g (e ν) * k (e ν) = Real.exp (-(∫ x, (f x+f' x) ∂ν.μ))
      have hfint : Integrable (fun x => f x) ν.μ :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport'
      have hfint' : Integrable (fun x => f' x) ν.μ :=
        f'.continuous.integrable_of_hasCompactSupport f'.hasCompactSupport'
      rw [heq, heq', ← Real.exp_add, integral_add hfint hfint', neg_add]
      rfl
  have integral_map_eq (R : ProbabilityMeasure (BoxProcess d)) (g : C(LaplaceCube, ℝ)) :
      (∫ x, g x ∂(R.map e).toMeasure) = ∫ ν, g (e ν) ∂R.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map he'.continuous.measurable.aemeasurable
      g.continuous.measurable.aestronglyMeasurable
  intro g hg
  simp_rw [integral_map_eq]
  change g ∈ (Algebra.adjoin ℝ S).toSubmodule at hg
  rw [Algebra.adjoin_eq_span] at hg
  have hi (R : ProbabilityMeasure (BoxProcess d)) (k : C(LaplaceCube, ℝ)) :
      Integrable (fun ν => k (e ν)) R.toMeasure :=
    (integrable_const ‖k‖).mono' (k.continuous.comp he'.continuous).measurable.aestronglyMeasurable
      (Eventually.of_forall fun ν => ContinuousMap.norm_coe_le_norm k (e ν))
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f,hf,heq⟩ := rep g hg
    simpa only [heq] using hlim f hf
  | zero => simp
  | add g k _ _ hg hk =>
    simpa only [add_apply, integral_add (hi _ _) (hi _ _)] using hg.add hk
  | smul c g _ hg =>
    simpa only [smul_apply, smul_eq_mul, integral_const_mul] using hg.const_mul c

/-- Any law with the specified Poisson Laplace functional is the
weak limit of the lattice point-process laws. -/
theorem lattice_box_limit_of_poisson_laplace {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P)
    {Q : ProbabilityMeasure (BoxProcess d)}
    (hQ : ∀ (f : Test d), (∀ x, 0 ≤ f x) →
      (∫ ν, Real.exp (-ν.eval f) ∂Q.toMeasure) =
        Real.exp (-(∫ x, (1-Real.exp (-f x)) ∂boxIntensity d))) :
    Tendsto (fun n => P.map (zeta n)) atTop (𝓝 Q) := by
  apply box_weak_of_laplace
  intro f hf
  rw [hQ f hf]
  have he (n : ℕ+) :
      (∫ ν, Real.exp (-PointMeasure.eval ν f) ∂(P.map (zeta n)).toMeasure) =
        ∫ ω, Real.exp (-(zeta n ω).eval f) ∂P.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map]
    have hm : AEStronglyMeasurable (fun ν : BoxProcess d => Real.exp (-ν.eval f))
        (P.toMeasure.map (zeta n)) :=
      (Real.continuous_exp.comp (PointMeasure.continuous_eval f).neg).measurable.aestronglyMeasurable
    exact integral_map continuous_zeta.measurable.aemeasurable hm
  simpa only [he] using lattice_laplace_functional_limit hd hP f hf

end ZeroAverageGFF
