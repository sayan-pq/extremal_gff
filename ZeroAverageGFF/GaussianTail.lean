module
public import ZeroAverageGFF.Estimates
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Logic.Equiv.Prod

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-! # Sitewise Gaussian tail bounds, uniform over all sites in the box -/

theorem transition_translate {R : Type} [AddCommGroup R] [One R] [DecidableEq R]
    (k : ℕ) (x y a : Fin d → R) :
    transition k (x + a) (y + a) = transition k x y := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [transition_succ, transition_succ, step, step]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [add_right_comm x a, add_sub_right_comm, ih, ih]

@[simp] theorem latticeGreen_self (x : Lattice d) : latticeGreen x x = variance d := by
  unfold variance latticeGreen
  exact tsum_congr fun k => by simpa using transition_translate k 0 0 x

@[simp] theorem torusGreen_self (x : Torus d n) :
    torusGreen x x = torusGreen (0 : Torus d n) 0 := by
  have ht (k : ℕ) : transition k x x = transition k (0 : Torus d n) 0 := by
    simpa using transition_translate k 0 0 x
  unfold torusGreen heatKernel
  simp_rw [ht]

theorem IsGFF.eval_mgf {S : Type} {G : S → S → ℝ} {P : ProbabilityMeasure (S → ℝ)}
    (h : IsGFF G P) (x : S) (t : ℝ) :
    mgf (fun ω => ω x) P.toMeasure t = Real.exp (G x x * t ^ 2 / 2) := by
  have hX : HasGaussianLaw (fun ω : S → ℝ => ω x) P.toMeasure :=
    h.gaussian.hasGaussianLaw_eval x
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq_gaussianReal, mgf_id_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg _ _), variance_eq_integral hX.aemeasurable,
    h.centered x]
  simp only [sub_zero, sq, h.covariance, zero_mul, zero_add]

theorem IsGFF.tail {S : Type} {G : S → S → ℝ} {P : ProbabilityMeasure (S → ℝ)}
    (h : IsGFF G P) (x : S) (u t : ℝ) (ht : 0 ≤ t) :
    prob P {ω | u ≤ ω x} ≤ Real.exp (-t * u + G x x * t ^ 2 / 2) := by
  have hm := h.eval_mgf x t
  have hp := (Real.exp_pos _).trans_eq hm.symm
  exact (measure_ge_le_exp_mul_mgf u ht (mgf_pos_iff.mp hp)).trans_eq
    (by rw [hm, Real.exp_add])

theorem threshold_pos (hd : 3 ≤ d) (δ : ℝ) :
    ∀ᶠ n : ℕ+ in atTop, 0 < threshold d n δ := by
  filter_upwards [centering_sq_bounds hd, centering_pos hd,
    (tendsto_log_size hd).eventually (eventually_gt_atTop (-2 * δ))] with n hb hc hL
  have hv := variance_pos hd
  apply pos_of_mul_pos_left _ hc.le
  rw [threshold, scale, add_mul, mul_right_comm, div_mul_cancel₀ _ hc.ne']
  linarith only [hb.1, mul_lt_mul_of_pos_left hL hv]

/-- Keeping the log-log term explicitly lets the boundary count absorb the
loss from the elementary exponential tail estimate. -/
theorem threshold_sq_lower (hd : 3 ≤ d) (δ : ℝ) :
    ∀ᶠ n : ℕ+ in atTop,
      let L := Real.log (((n : ℕ) : ℝ)^d)
      variance d * (2 * L - (Real.log L + Real.log (4 * Real.pi)) + 2 * δ)
        ≤ threshold d n δ ^ 2 := by
  filter_upwards [centering_pos hd, (tendsto_log_size hd).eventually (eventually_gt_atTop 0)]
    with n hc hL
  let L := Real.log (((n : ℕ) : ℝ)^d)
  let s := Real.sqrt (2 * L)
  let c := Real.log L + Real.log (4 * Real.pi)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos zero_lt_two hL)
  have hv := variance_pos hd
  have hb : variance d * (2 * L - c) ≤ centering d n ^ 2 := by
    change variance d * (2 * L - c) ≤ (Real.sqrt (variance d) * (s - c / (2 * s)))^2
    rw [mul_pow, Real.sq_sqrt hv.le]
    apply mul_le_mul_of_nonneg_left _ hv.le
    have he := div_mul_cancel₀ c (mul_pos zero_lt_two hs).ne'
    have hs2 : s ^ 2 = 2 * L := Real.sq_sqrt (mul_pos zero_lt_two hL).le
    nlinarith [sq_nonneg (c / (2*s))]
  have hscale : scale d n * δ * centering d n = variance d * δ := by
    rw [scale, mul_right_comm, div_mul_cancel₀ _ hc.ne']
  change variance d * (2 * L - c + 2 * δ) ≤ (scale d n * δ + centering d n) ^ 2
  linarith only [hb, hscale, sq_nonneg (scale d n * δ)]


theorem exponent_bound {v w u L c δ : ℝ} (hv : 1 ≤ v)
    (hu : v * (2 * L - c + 2 * δ) ≤ u ^ 2) (hw : |w - v| * u^2 ≤ 1) :
    -(u / v) * u + w * (u / v)^2 / 2 ≤ -L + c / 2 - δ + 1 / 2 := by
  have hp : 0 < v := zero_lt_one.trans_le hv
  have h1 : (w - v) * u^2 ≤ v^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    exact hw.trans (by nlinarith)
  field_simp
  linarith only [h1, mul_le_mul_of_nonneg_left hu hp.le]

theorem log_correction (hd : 3 ≤ d) (δ : ℝ) :
    ∀ᶠ n : ℕ+ in atTop,
      let r := ((n : ℕ) : ℝ)
      (Real.log (Real.log (r^d)) + Real.log (4 * Real.pi)) / 2 - δ + 1 / 2 ≤
        Real.log r / 8 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_size hd)
  filter_upwards [ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / (8*d) by positivity)),
    (tendsto_log_size hd).eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp tendsto_side).eventually
      (eventually_ge_atTop (8 * (Real.log (4 * Real.pi) - 2 * δ + 1)))] with n h hL hside
  let r := ((n : ℕ) : ℝ)
  change Real.log (Real.log (r^d)) / Real.log (r^d) < 1 / (8*d) at h
  rw [div_lt_div_iff₀ hL (by positivity), one_mul, Real.log_pow] at h
  have he : Real.log (d * Real.log r) * 8 < Real.log r := by
    apply lt_of_mul_lt_mul_right _ hd'.le
    linarith only [h]
  change 8 * (Real.log (4 * Real.pi) - 2 * δ + 1) ≤ Real.log r at hside
  change (Real.log (Real.log (r^d)) + Real.log (4 * Real.pi)) / 2 - δ + 1 / 2 ≤ _
  rw [Real.log_pow]
  linarith only [he, hside]

def siteBound (d : ℕ) (n : ℕ+) :=
  ((n : ℕ) : ℝ) ^ (1 / 8 : ℝ) / ((n : ℕ) : ℝ) ^ d

/-- A common one-point bound for both fields. The torus case tolerates a
perturbation of the variance by at most one inverse squared threshold. -/
theorem site_tail (hd : 3 ≤ d) (δ : ℝ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ {S : Type} {G : S → S → ℝ} {P : ProbabilityMeasure (S → ℝ)},
      IsGFF G P → ∀ x, |G x x - variance d| * threshold d n δ ^ 2 ≤ 1 →
      prob P {ω | threshold d n δ ≤ ω x} ≤ siteBound d n := by
  filter_upwards [threshold_pos hd δ, threshold_sq_lower hd δ, log_correction hd δ,
    tendsto_side.eventually (eventually_gt_atTop 0)] with n hu hth hlog hr
  intro S G P hP x hG
  let r := ((n : ℕ) : ℝ)
  apply (hP.tail x _ _ (div_pos hu (variance_pos hd)).le).trans
  have he := exponent_bound (variance_one_le hd) hth hG
  have hupp := he.trans (show _ ≤ Real.log r * (1 / 8) - Real.log (r ^ d) by linarith only [hlog])
  apply (Real.exp_le_exp.mpr hupp).trans_eq
  rw [Real.exp_sub, Real.exp_log (pow_pos hr _), ← Real.rpow_def_of_pos hr]
  rfl

end ZeroAverageGFF
