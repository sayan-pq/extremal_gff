module
public import ZeroAverageGFF.HeatPositive
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The semigroup identity from uniqueness of the finite heat equation -/

@[expose] public section
noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

private def stepLinear : (Torus d n → ℝ) →ₗ[ℝ] (Torus d n → ℝ) where
  toFun := step
  map_add' := step_add
  map_smul' c f := by
    funext x
    change step (fun z => c * f z) x = c * step f x
    unfold step
    simp_rw [← mul_add, ← mul_sum, mul_div_assoc]

private def generator : (Torus d n → ℝ) →L[ℝ] (Torus d n → ℝ) :=
  (stepLinear - LinearMap.id).toContinuousLinearMap

private theorem generator_apply (f : Torus d n → ℝ) (x : Torus d n) :
    generator f x = step f x - f x := rfl

theorem heatKernel_semigroup (s t : ℝ) (x y : Torus d n) :
    heatKernel (s+t) x y = ∑ z : Torus d n, heatKernel s x z * heatKernel t z y := by
  classical
  let f := fun u (a : Torus d n) => heatKernel (u+t) a y
  let g := fun u (a : Torus d n) => ∑ z : Torus d n, heatKernel u a z * heatKernel t z y
  have hf (u : ℝ) : HasDerivAt f (generator (f u)) u := by
    apply hasDerivAt_pi.mpr
    intro a
    rw [generator_apply]
    have h := (hasDerivAt_heatKernel (u+t) a y).comp u ((hasDerivAt_id u).add_const t)
    rw [mul_one] at h
    exact h
  have hg (u : ℝ) : HasDerivAt g (generator (g u)) u := by
    apply hasDerivAt_pi.mpr
    intro a
    rw [generator_apply]
    have h := HasDerivAt.fun_sum (u := (univ : Finset (Torus d n))) fun z _ =>
      (hasDerivAt_heatKernel u a z).mul_const (heatKernel t z y)
    convert h using 1
    unfold g
    simp_rw [sub_mul, sum_sub_distrib]
    rw [step_sum]
    congr 1
    apply sum_congr rfl
    intro z _
    have he := congrFun ((stepLinear (d := d) (n := n)).map_smul (heatKernel t z y)
      (fun v => heatKernel u v z)) a
    change step (fun v => heatKernel t z y * heatKernel u v z) a =
      heatKernel t z y * step (fun v => heatKernel u v z) a at he
    simpa only [mul_comm (heatKernel t z y)] using he
  have h0 : f 0 = g 0 := by
    funext a
    simp [f, g, ite_mul]
  have he := ODE_solution_unique_univ (v := fun _ => generator (d := d) (n := n))
    (s := fun _ => univ) (t₀ := 0)
    (fun _ => generator.lipschitzWith.lipschitzOnWith)
    (fun u => ⟨hf u, mem_univ _⟩) (fun u => ⟨hg u, mem_univ _⟩) h0
  exact congrFun (congrFun he s) x


theorem heatKernel_geometric (hd : 0 < d) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (k : ℕ) (t : ℝ), (k : ℝ) ≤ t →
      ∀ x y : Torus d n,
        |heatKernel t x y - 1 / ((n : ℕ) : ℝ)^d| ≤ q^k := by
  obtain ⟨ε, hε, hb⟩ := heatKernel_uniform_minorization (n := n) hd (t := 1) one_pos
  let C := (Fintype.card (Torus d n) : ℝ)
  have hC : 0 < C := by unfold C; exact_mod_cast Fintype.card_pos
  have hcard : C = ((n : ℕ) : ℝ)^d := by
    unfold C
    simp [ZMod.card]
  have hεC : C * ε ≤ 1 := by
    have h := sum_le_sum (s := (univ : Finset (Torus d n))) fun z _ => hb 0 z
    simpa only [sum_const, card_univ, nsmul_eq_mul, heatKernel_row_sum hd] using h
  let q := 1 - C * ε / 2
  have hq : 0 < q := by unfold q; linarith
  refine ⟨q, hq, by unfold q; linarith [mul_pos hC hε], ?_⟩
  intro k
  induction k with
  | zero =>
    intro t ht x y
    have ht' : 0 ≤ t := by simpa using ht
    have hn := heatKernel_nonneg ht' x y
    have hrow := heatKernel_row_sum hd t x
    have hle : heatKernel t x y ≤ 1 := by
      rw [← hrow]
      exact single_le_sum (f := fun z => heatKernel t x z) (fun z _ => heatKernel_nonneg ht' x z) (mem_univ y)
    have hc : 1 / ((n : ℕ) : ℝ)^d ≤ 1 := by
      rw [← hcard]
      exact div_le_one_of_le₀ (by unfold C; exact_mod_cast Fintype.card_pos (α := Torus d n)) hC.le
    rw [pow_zero, abs_le]
    constructor <;> linarith [show 0 ≤ 1 / ((n : ℕ) : ℝ)^d by positivity]
  | succ k ih =>
    intro t ht x y
    let c := 1 / ((n : ℕ) : ℝ)^d
    let f := fun z : Torus d n => heatKernel (t-1) z y - c
    have hz : ∑ z, f z = 0 := by
      simp only [f, sum_sub_distrib, heatKernel_column_sum hd, sum_const, card_univ, nsmul_eq_mul]
      change 1 - C * c = 0
      unfold c
      rw [← hcard]
      field_simp; ring
    have he : heatKernel t x y - c = ∑ z, heatKernel 1 x z * f z := by
      simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, heatKernel_row_sum hd, one_mul]
      rw [← heatKernel_semigroup, show 1 + (t - 1) = t by ring]
    have hkt : (k : ℝ) ≤ t - 1 := by push_cast at ht; linarith
    rw [he, pow_succ]
    refine (heatKernel_contract hd hb f hz (fun z => ih _ hkt z y) x).trans ?_
    change (1 - C * ε) * q^k ≤ q^k * q
    rw [mul_comm (q^k)]
    exact mul_le_mul_of_nonneg_right (by unfold q; linarith [mul_pos hC hε]) (pow_nonneg hq.le _)


theorem torusHeatRelaxation : TorusHeatRelaxation := by
  intro d hd n x y
  obtain ⟨q, hq, hq', hb⟩ := heatKernel_geometric (n := n) (by omega : 0 < d)
  let c := 1 / ((n : ℕ) : ℝ)^d
  let a := Real.log q
  have ha : a < 0 := Real.log_neg hq hq'
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      |heatKernel t x y - c| ≤ Real.exp (-a) * Real.exp (a*t) := by
    apply (hb ⌊t⌋₊ t (Nat.floor_le ht) x y).trans
    rw [← Real.exp_log hq, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have hh := Nat.lt_floor_add_one t
    change (⌊t⌋₊ : ℝ) * a ≤ -a + a*t
    nlinarith only [mul_le_mul_of_nonpos_left hh.le ha.le]
  have hcont : Continuous (fun t => heatKernel t x y - c) :=
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heatKernel t x y).continuousAt).sub
      continuous_const
  constructor
  · change Integrable (fun t => heatKernel t x y - c) (volume.restrict (Ioi 0))
    have hi := (integrableOn_exp_mul_Ioi ha 0).const_mul (Real.exp (-a))
    apply hi.mono' hcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.norm_eq_abs _ ▸ hbound t (mem_Ioi.mp ht).le
  · change Tendsto (fun t => heatKernel t x y) atTop (𝓝 c)
    rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).mpr tendsto_id)).const_mul
      (Real.exp (-a))
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact hbound t ht

theorem lemma_2_6 : Lemma26 := lemma_2_6_of_relaxation torusHeatRelaxation

end ZeroAverageGFF
