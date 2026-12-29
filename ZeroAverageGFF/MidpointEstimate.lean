module
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The midpoint error bound for the Gaussian-profile sum -/

@[expose] public section
noncomputable section

open MeasureTheory Set intervalIntegral Finset
open scoped Interval Topology
open Filter

namespace ZeroAverageGFF

/-- The midpoint rule on a symmetric interval, using the quadratic Taylor bound. -/
theorem midpoint_error_of_taylor_bound {f : ℝ → ℝ} {x h M slope : ℝ}
    (hh : 0 ≤ h) (hf : ContinuousOn f (Icc (x-h) (x+h)))
    (ht : ∀ t ∈ Icc (x-h) (x+h), |f t - (f x + slope * (t-x))| ≤ M * (t-x)^2 / 2) :
    |(2*h) * f x - ∫ t in (x-h)..(x+h), f t| ≤ M * h^3 / 3 := by
  let a := x-h
  let b := x+h
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hi (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable g volume a b :=
    hg.intervalIntegrable _ _
  have hfi : IntervalIntegrable f volume a b :=
    (by simpa only [uIcc_of_le hab] using hf : ContinuousOn f (uIcc a b)).intervalIntegrable
  have hlin : (∫ t in a..b, f x + slope * (t-x)) = (2*h) * f x := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => f x * t + slope * (t-x)^2 / 2)]
    · dsimp [a, b]
      ring
    · intro t _
      convert (((hasDerivAt_id t).const_mul (f x)).add
        ((((hasDerivAt_id t).sub_const x).pow 2).const_mul slope |>.div_const 2)) using 1
      · funext u
        simp
      · norm_num; ring
    · exact hi _ (by fun_prop)
  have hquad : (∫ t in a..b, M * (t-x)^2 / 2) = M * h^3 / 3 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => M * (t-x)^3 / 6)]
    · dsimp [a, b]
      ring
    · intro t _
      convert ((((hasDerivAt_id t).sub_const x).pow 3).const_mul M |>.div_const 6) using 1
      · funext u
        simp
      · norm_num; ring
    · exact hi _ (by fun_prop)
  rw [← hlin, ← integral_sub (hi _ (by fun_prop)) hfi, ← hquad]
  refine (abs_integral_le_integral_abs hab).trans (integral_mono_on hab ?_ (hi _ (by fun_prop)) ?_)
  · exact ((hi _ (by fun_prop)).sub hfi).abs
  · intro t htmem
    rw [abs_sub_comm]
    exact ht t htmem


/-- A bound on the second derivative controls the error on a unit cell. -/
theorem midpoint_error_le {f : ℝ → ℝ} {x M : ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc (x-1/2) (x+1/2)))
    (hM : ∀ t ∈ Icc (x-1/2) (x+1/2), |iteratedDeriv 2 f t| ≤ M) :
    |f x - ∫ t in (x-1/2)..(x+1/2), f t| ≤ M / 24 := by
  have hx : x ∈ Icc (x-1/2) (x+1/2) := ⟨by linarith, by linarith⟩
  have hb (t : ℝ) (ht : t ∈ Icc (x-1/2) (x+1/2)) :
      |f t - (f x + deriv f x * (t-x))| ≤ M * (t-x)^2 / 2 := by
    by_cases hxt : x = t
    · subst t
      simp
    have hsub : uIcc x t ⊆ Icc (x-1/2) (x+1/2) :=
      uIcc_subset_Icc hx ht
    obtain ⟨y, hy, he⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxt (hf.mono hsub)
    have hdiff : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).differentiableAt (by norm_num)
    have hdw : derivWithin f (uIcc x t) x = deriv f x :=
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hxt x left_mem_uIcc)
    norm_num [iteratedDerivWithin_one, hdw, smul_eq_mul] at he
    rw [mul_comm (deriv f x), he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t-x)), abs_two]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM y (hsub (uIoo_subset_uIcc_self hy))) (sq_nonneg _)) (by norm_num)
  convert midpoint_error_of_taylor_bound (h := 1/2) (by norm_num) hf.continuousOn hb using 1 <;>
    norm_num; ring


/-- Sum the unit-cell midpoint errors over a finite block. -/
theorem sum_midpoint_error_le {f bound : ℝ → ℝ} (x : ℝ) (N : ℕ)
    (hf : ∀ j < N, ContDiffOn ℝ 2 f (Icc (x+j-1/2) (x+j+1/2)))
    (hb : ∀ j < N, ∀ t ∈ Icc (x+j-1/2) (x+j+1/2),
      |iteratedDeriv 2 f t| ≤ bound (x+j)) :
    |(∑ j ∈ range N, f (x+j)) - ∫ t in (x-1/2)..(x+N-1/2), f t| ≤
      ∑ j ∈ range N, bound (x+j) / 24 := by
  let a (j : ℕ) := x+j-1/2
  have ha (j : ℕ) : a (j+1) = x+j+1/2 := by
    dsimp [a]
    push_cast
    ring
  have hI (j : ℕ) (hj : j < N) : IntervalIntegrable f volume (a j) (a (j+1)) := by
    rw [ha]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show a j ≤ x+j+1/2 by dsimp [a]; linarith)]
    exact (hf j hj).continuousOn
  have hs := sum_integral_adjacent_intervals hI
  have ha0 : a 0 = x-1/2 := by simp [a]
  rw [ha0] at hs
  rw [← hs, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [ha]
  exact midpoint_error_le (hf j (mem_range.mp hj)) (hb j (mem_range.mp hj))


theorem tsum_midpoint_error_le {f bound : ℝ → ℝ} (x : ℝ)
    (hf : ∀ j : ℕ, ContDiffOn ℝ 2 f (Icc (x+j-1/2) (x+j+1/2)))
    (hb : ∀ j : ℕ, ∀ t ∈ Icc (x+j-1/2) (x+j+1/2),
      |iteratedDeriv 2 f t| ≤ bound (x+j))
    (hi : IntegrableOn f (Ioi (x-1/2)))
    (hs : Summable fun j : ℕ => f (x+j))
    (hbs : Summable fun j : ℕ => bound (x+j) / 24) :
    |(∑' j : ℕ, f (x+j)) - ∫ t in Ioi (x-1/2), f t| ≤
      ∑' j : ℕ, bound (x+j) / 24 := by
  have hat : Tendsto (fun N : ℕ => x + N - 1/2) atTop atTop := by
    refine tendsto_atTop.mpr fun c => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (c - x + 1/2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hit := intervalIntegral_tendsto_integral_Ioi (x-1/2) hi hat
  exact le_of_tendsto_of_tendsto (hs.hasSum.tendsto_sum_nat.sub hit).abs
    hbs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N =>
      sum_midpoint_error_le x N (fun j _ => hf j) (fun j _ => hb j))

end ZeroAverageGFF
