module
public import ZeroAverageGFF.HeatSemigroup
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Fourier diagonalization of the torus walk -/

@[expose] public section
noncomputable section
open Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- Product of the standard characters in the torus coordinates. -/
def torusCharacter (m x : Torus d n) : ℂ :=
  ∏ i, ZMod.stdAddChar (m i * x i)

def torusStepEigenvalue (m : Torus d n) : ℝ :=
  (∑ i, Real.cos (2*Real.pi*(m i).val/(n : ℕ))) / d

private theorem torusCharacter_add (m x y : Torus d n) :
    torusCharacter m (x+y) = torusCharacter m x * torusCharacter m y := by
  simp only [torusCharacter, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, prod_mul_distrib]

private theorem torusCharacter_single (m : Torus d n) (i : Fin d) (v : ZMod n) :
    torusCharacter m (Pi.single i v) = ZMod.stdAddChar (m i * v) := by
  classical
  unfold torusCharacter
  rw [prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem norm_torusCharacter (m x : Torus d n) : ‖torusCharacter m x‖ = 1 := by
  simp [torusCharacter, norm_prod, ZMod.stdAddChar_apply]

private theorem sum_torusCharacter (x : Torus d n) :
    (∑ m : Torus d n, torusCharacter m x) =
      if x = 0 then ((n : ℕ) : ℂ)^d else 0 := by
  classical
  have hsum (t : ZMod n) : (∑ i : ZMod n, ZMod.stdAddChar (i*t)) =
      if t = 0 then ((n : ℕ) : ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · simpa only [mul_comm, AddChar.mulShift_apply] using
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (n : ℕ) h)
  unfold torusCharacter
  rw [← Fintype.prod_sum (fun i (j : ZMod n) => ZMod.stdAddChar (j*x i))]
  simp_rw [hsum]
  by_cases h : x = 0
  · subst x
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hx
      exact h (funext hx)
    rw [ite_eq_right h, prod_eq_zero (mem_univ i) (ite_eq_right hi)]

private theorem stdAddChar_add_neg (m : ZMod n) :
    ZMod.stdAddChar m + ZMod.stdAddChar (-m) =
      (2 : ℂ) * (Real.cos (2*Real.pi*m.val/(n : ℕ)) : ℂ) := by
  have hval : ((m.val : ℤ) : ZMod n) = m := by simp
  conv_lhs => rw [← hval, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show (2 : ℂ) * Real.pi * Complex.I * m.val / (n : ℕ) =
    (2 * Real.pi * m.val / (n : ℕ)) * Complex.I by ring,
    show (2 : ℂ) * Real.pi * Complex.I * (- (m.val : ℂ)) / (n : ℕ) =
    -(2 * Real.pi * m.val / (n : ℕ) * Complex.I) by ring]
  ring_nf

private def torusStepComplex (f : Torus d n → ℂ) (x : Torus d n) : ℂ :=
  (∑ i : Fin d, (f (x+Pi.single i 1) + f (x-Pi.single i 1))) / (2*(d : ℂ))

private theorem torusStepComplex_ofReal (f : Torus d n → ℝ) (x : Torus d n) :
    (step f x : ℂ) = torusStepComplex (fun z => (f z : ℂ)) x := by
  unfold step torusStepComplex
  push_cast
  rfl

private theorem torusStepComplex_smul_character (a : ℂ) (m x y : Torus d n) :
    torusStepComplex (fun z => a * torusCharacter m (z-y)) x =
      a * (torusStepEigenvalue m : ℂ) * torusCharacter m (x-y) := by
  classical
  unfold torusStepComplex torusStepEigenvalue
  have hneg (i : Fin d) : -(Pi.single i (1 : ZMod n) : Torus d n) = Pi.single i (-1) := by
    ext j
    by_cases h : j = i <;> simp [h]
  simp only [add_sub_right_comm x, sub_right_comm x, sub_eq_add_neg (x-y),
    torusCharacter_add, hneg, torusCharacter_single, mul_one, mul_neg, ← mul_assoc, ← mul_add,
    stdAddChar_add_neg, ← mul_sum]
  push_cast
  by_cases hd : d = 0
  · simp [hd]
  · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp

/-- The exact discrete-time Fourier expansion on the torus. -/
theorem torus_transition_fourier (k : ℕ) (x y : Torus d n) :
    (transition k x y : ℂ) = (((n : ℕ) : ℂ)^d)⁻¹ *
      ∑ m : Torus d n, (torusStepEigenvalue m : ℂ)^k * torusCharacter m (x-y) := by
  classical
  let C := (((n : ℕ) : ℂ)^d)⁻¹
  have hC : C * ((n : ℕ) : ℂ)^d = 1 := inv_mul_cancel₀ (by exact_mod_cast
    (show (n : ℕ)^d ≠ 0 by positivity))
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, sum_torusCharacter, sub_eq_zero, transition_zero]
    split
    · simpa only [Complex.ofReal_one] using hC.symm
    · simp
  | succ k ih =>
    rw [transition_succ, torusStepComplex_ofReal]
    simp_rw [ih, mul_sum]
    unfold torusStepComplex
    simp_rw [← sum_add_distrib]
    rw [sum_comm]
    simp_rw [sum_div]
    apply sum_congr rfl
    intro m _
    calc
      _ = torusStepComplex (fun z => (C*(torusStepEigenvalue m : ℂ)^k) *
        torusCharacter m (z-y)) x := by
        unfold torusStepComplex
        rw [sum_div]
        simp only [mul_assoc, C]
      _ = _ := by rw [torusStepComplex_smul_character, pow_succ]; ring


/-- Poissonization exponentiates the discrete Fourier eigenvalues. -/
theorem torus_heatKernel_fourier (t : ℝ) (x y : Torus d n) :
    (heatKernel t x y : ℂ) = (((n : ℕ) : ℂ)^d)⁻¹ *
      ∑ m : Torus d n, (Real.exp (t*(torusStepEigenvalue m-1)) : ℂ) *
        torusCharacter m (x-y) := by
  let a (m : Torus d n) := (t : ℂ)*(torusStepEigenvalue m : ℂ)
  let c (m : Torus d n) := torusCharacter m (x-y)
  let C := (((n : ℕ) : ℂ)^d)⁻¹
  have he (m : Torus d n) :
      HasSum (fun k : ℕ => a m ^ k / (k.factorial : ℂ) * c m) (Complex.exp (a m)*c m) := by
    have h := (NormedSpace.expSeries_div_summable (a m)).hasSum
    rw [← congrFun NormedSpace.exp_eq_tsum_div (a m), ← Complex.exp_eq_exp_ℂ] at h
    exact h.mul_right _
  have h := (hasSum_sum (s := (univ : Finset (Torus d n))) (fun m _ => he m)).mul_left
    (C * (Real.exp (-t) : ℂ))
  unfold heatKernel
  rw [Complex.ofReal_tsum]
  calc
    _ = ∑' k : ℕ, (C * (Real.exp (-t) : ℂ)) *
        ∑ m : Torus d n, a m ^ k / (k.factorial : ℂ) * c m := by
      apply tsum_congr
      intro k
      push_cast
      rw [torus_transition_fourier]
      dsimp [a, c, C]
      simp only [mul_pow, mul_sum]
      apply sum_congr rfl
      intro m _
      ring
    _ = (C*(Real.exp (-t) : ℂ)) * ∑ m : Torus d n, Complex.exp (a m)*c m := h.tsum_eq
    _ = _ := by
      rw [mul_assoc, mul_sum]
      congr 1
      apply sum_congr rfl
      intro m _
      rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp [a]
      push_cast
      ring_nf

/-- The smallest nonzero cyclic angle yields a gap of at least
`8 / (d * n²)`. -/
theorem torusStepEigenvalue_gap (hd : 0 < d) {m : Torus d n} (hm : m ≠ 0) :
    8/(d * ((n : ℕ) : ℝ)^2) ≤ 1 - torusStepEigenvalue m := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  let r : ℝ := (m i).val
  let N : ℝ := (n : ℕ)
  have hN : 0 < N := hn'
  have hri : 1 ≤ (m i).val := by
    by_contra! hh
    have hz : (m i).val = 0 := by omega
    exact hi ((ZMod.val_eq_zero (m i)).mp hz)
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast hri
  have hrN : r+1 ≤ N := by
    dsimp [r, N]
    exact_mod_cast (Nat.succ_le_of_lt (ZMod.val_lt (m i)))
  let u := min r (N-r)
  have hu : 1 ≤ u := le_min hr (by linarith)
  have hu' : u ≤ N/2 := by dsimp [u]; rcases le_total r (N-r) with h | h
                                             <;> simp only [min_eq_left h, min_eq_right h] <;> linarith
  have hcos : Real.cos (2*Real.pi*r/N) = Real.cos (2*Real.pi*u/N) := by
    dsimp [u]
    rcases le_total r (N-r) with hh | hh
    · rw [min_eq_left hh]
    · rw [min_eq_right hh, show 2*Real.pi*(N-r)/N = 2*Real.pi - 2*Real.pi*r/N by field_simp [hN.ne'],
        Real.cos_two_pi_sub]
  have hp : 0 ≤ Real.pi*u/N := by positivity
  have hp' : Real.pi*u/N ≤ Real.pi/2 := by
    apply (div_le_iff₀ hn').mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu' Real.pi_pos.le]
  have hsin := Real.mul_le_sin hp hp'
  have hs : 2/N ≤ Real.sin (Real.pi*u/N) := by
    have hh : 2/Real.pi*(Real.pi*u/N) = 2*u/N := by field_simp
    rw [hh] at hsin
    exact (div_le_div_of_nonneg_right (by linarith) hn'.le).trans hsin
  have hcoord : 8/N^2 ≤ 1-Real.cos (2*Real.pi*r/N) := by
    rw [hcos, show 2*Real.pi*u/N = 2*(Real.pi*u/N) by ring, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (Real.pi*u/N)]
    have hh := pow_le_pow_left₀ (show 0 ≤ 2/N by positivity) hs 2
    norm_num [div_pow] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 2 by norm_num)
    convert hh' using 1 <;> ring
  have hsum : 8/N^2 ≤ ∑ j : Fin d, (1-Real.cos (2*Real.pi*(m j).val/(n : ℕ))) :=
    hcoord.trans (single_le_sum (f := fun j => 1-Real.cos (2*Real.pi*(m j).val/(n : ℕ))) (fun j _ => sub_nonneg.mpr (Real.cos_le_one _)) (mem_univ i))
  unfold torusStepEigenvalue
  rw [show 8/(d*((n : ℕ) : ℝ)^2) = (8/N^2)/d by dsimp [N]; field_simp [hn'.ne', hd'.ne']]
  apply (div_le_iff₀ hd').mpr
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  rwa [sub_mul, one_mul, div_mul_cancel₀ _ hd'.ne']


/-- The centered heat kernel decays at the inverse-square spectral rate. -/
theorem torus_heatKernel_centered_le_exp (hd : 0 < d) {t : ℝ}
    (ht : 0 ≤ t) (x y : Torus d n) :
    |heatKernel t x y - 1 / ((n : ℕ) : ℝ)^d| ≤
      Real.exp (-(8/(d*((n : ℕ) : ℝ)^2))*t) := by
  classical
  let C := (((n : ℕ) : ℂ)^d)⁻¹
  let q := Real.exp (-(8/(d*((n : ℕ) : ℝ)^2))*t)
  let f (m : Torus d n) :=
    (Real.exp (t*(torusStepEigenvalue m-1)) : ℂ)*torusCharacter m (x-y)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn' : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hf : f 0 = 1 := by
    have hzero : torusStepEigenvalue (0 : Torus d n) = 1 := by
      simp [torusStepEigenvalue, ZMod.val_zero, hd']
    simp [f, hzero, torusCharacter]
  have hsplit : (∑ m : Torus d n, f m) = 1 + ∑ m ∈ univ.erase 0, f m := by
    rw [← hf, add_comm, sum_erase_add _ _ (mem_univ _)]
  have hc : ‖C‖ = (((n : ℕ) : ℝ)^d)⁻¹ := by
    unfold C
    rw [norm_inv, norm_pow, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hn'.le]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, torus_heatKernel_fourier]
  change ‖C * (∑ m : Torus d n, f m) - _‖ ≤ q
  have hcast : ((1 / ((n : ℕ) : ℝ)^d : ℝ) : ℂ) = C := by push_cast [C, one_div]; rfl
  rw [hcast, hsplit, mul_add, mul_one, add_sub_cancel_left, norm_mul, hc]
  have hpt (m : Torus d n) (hm : m ∈ univ.erase (0 : Torus d n)) : ‖f m‖ ≤ q := by
    unfold f q
    rw [norm_mul, norm_torusCharacter, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hg := torusStepEigenvalue_gap hd (mem_erase.mp hm).1
    nlinarith only [mul_le_mul_of_nonneg_left hg ht]
  have hsum : ‖∑ m ∈ univ.erase (0 : Torus d n), f m‖ ≤ ((n : ℕ) : ℝ)^d*q := by
    calc
      _ ≤ ∑ m ∈ univ.erase (0 : Torus d n), ‖f m‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Torus d n, q := (sum_le_sum hpt).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => (Real.exp_pos _).le))
      _ = _ := by
        simp [ZMod.card]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])


open MeasureTheory Set in
/-- At the mixing cutoff, the long-time Green integral is bounded by
the inverse gap times the stationary mass. -/
theorem torus_heatKernel_long_integral (hd : 0 < d) (x y : Torus d n) :
    let gap := 8/(d*((n : ℕ) : ℝ)^2)
    let T := Real.log (((n : ℕ) : ℝ)^d)/gap
    (∫ t in Ioi T, |heatKernel t x y - 1/((n : ℕ) : ℝ)^d|) ≤
      1/(gap*((n : ℕ) : ℝ)^d) := by
  let gap : ℝ := 8/(d*((n : ℕ) : ℝ)^2)
  let V : ℝ := ((n : ℕ) : ℝ)^d
  let T := Real.log V/gap
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hV1 : 1 ≤ V := one_le_pow₀ hn
  have hT : 0 ≤ T := div_nonneg (Real.log_nonneg hV1) hgap.le
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hgap) T
  have hpt (t : ℝ) (ht : t ∈ Ioi T) :
      |heatKernel t x y - 1/V| ≤ Real.exp (-gap*t) :=
    torus_heatKernel_centered_le_exp hd (hT.trans (le_of_lt ht)) x y
  have hf : IntegrableOn (fun t => |heatKernel t x y - 1/V|) (Ioi T) := by
    refine hi.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      exact continuous_abs.comp ((continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_heatKernel t x y).continuousAt).sub continuous_const)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_abs]
      exact hpt t ht
  change (∫ t in Ioi T, |heatKernel t x y - 1/V|) ≤ 1/(gap*V)
  apply (setIntegral_mono_on hf hi measurableSet_Ioi hpt).trans_eq
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hgap),
    show -gap*T = -Real.log V by dsimp [T]; field_simp,
    Real.exp_neg, Real.exp_log hV]
  ring

end ZeroAverageGFF
