module
public import ZeroAverageGFF.GaussianTail
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The Gaussian tail estimates in the lattice extremal-process proof -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace ZeroAverageGFF

/-- Mills bounds for the unnormalized Gaussian density. The lower bound
uses one integration by parts, as in (8) of Chiarini–Cipriani–Hazra. -/
theorem gaussian_integral_mills {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    let f (x : ℝ) := Real.exp (-x^2/(2*v))
    (1-v/t^2)*(v/t*f t) ≤ (∫ x in Ioi t, f x) ∧
      (∫ x in Ioi t, f x) ≤ v/t*f t := by
  let f (x : ℝ) := Real.exp (-x^2/(2*v))
  let g (x : ℝ) := v/x*f x
  let e (x : ℝ) := v/x^2*f x
  have hder (x : ℝ) (hx : x ∈ Ici t) : HasDerivAt g (-f x - e x) x := by
    have hp : 0 < x := ht.trans_le hx
    have h₁ : HasDerivAt f ((-x/v)*f x) x := by
      have hd := (((hasDerivAt_id x).pow 2).neg.div_const (2*v)).exp
      change HasDerivAt f (f x * (-(2*x^1*1)/(2*v))) x at hd
      convert hd using 1
      ring
    have h₂ : HasDerivAt (fun y : ℝ => v/y) (-v/x^2) x := by
      convert (hasDerivAt_const x v).div (hasDerivAt_id x) hp.ne' using 1
      · rfl
      · simp
    convert h₂.mul h₁ using 1
    dsimp [e]
    field_simp
    ring
  have hn (x : ℝ) : 0 ≤ f x := (Real.exp_pos _).le
  have he (x : ℝ) : 0 ≤ e x := by dsimp [e]; positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul v)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      dsimp [g]
      have hp : 0 < x := zero_lt_one.trans_le hx
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hp : 0 < x := zero_lt_one.trans_le hx
      apply mul_le_of_le_one_right (div_nonneg hv.le hp.le)
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
  have hdneg (x : ℝ) (_ : x ∈ Ioi t) : -f x - e x ≤ 0 := by
    linarith only [hn x, he x]
  have hi := integral_Ioi_of_hasDerivAt_of_nonpos' hder hdneg hlim
  have hfi : IntegrableOn f (Ioi t) := by
    have hf := integrable_exp_neg_mul_sq (b := 1/(2*v)) (by positivity)
    convert hf.integrableOn using 1
    funext x
    dsimp [f]
    congr 1
    ring
  have hei : IntegrableOn e (Ioi t) := by
    apply (hfi.const_mul (v/t^2)).mono' (by dsimp [e, f]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : t < x := hx
    change ‖e x‖ ≤ (v/t^2)*f x
    rw [Real.norm_of_nonneg (he x)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hv.le (sq_pos_of_pos ht)
        (pow_le_pow_left₀ ht.le hx'.le _)) (hn x)
  have hneg : IntegrableOn (fun x => -f x) (Ioi t) := hfi.neg
  rw [integral_sub hneg hei, integral_neg, zero_sub] at hi
  have he0 : 0 ≤ ∫ x in Ioi t, e x := integral_nonneg he
  have he1 : (∫ x in Ioi t, e x) ≤ (v/t^2)*(∫ x in Ioi t, f x) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hei (hfi.const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hv.le
            (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le (show t ≤ x from hx.le) _)) (hn x))
  have hu : (∫ x in Ioi t, f x) ≤ g t := by linarith only [hi, he0]
  have hh := mul_le_mul_of_nonneg_left hu (div_nonneg hv.le (sq_nonneg t))
  change (1-v/t^2)*g t ≤ (∫ x in Ioi t, f x) ∧ _
  exact ⟨by rw [sub_mul, one_mul]; linarith only [hi, he1, hh], hu⟩

/-- Mills bounds for the tail of any centered Gaussian law of positive
variance. -/
theorem gaussianReal_mills {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    let b := Real.sqrt (v : ℝ) / (Real.sqrt (2*Real.pi)*t) *
      Real.exp (-t^2/(2*(v : ℝ)))
    (1-(v : ℝ)/t^2)*b ≤ (gaussianReal 0 v).real (Ioi t) ∧
      (gaussianReal 0 v).real (Ioi t) ≤ b := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  let c := (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
  let f (x : ℝ) := Real.exp (-x^2/(2*(v : ℝ)))
  have hmeasure : (gaussianReal 0 v).real (Ioi t) = c * (∫ x in Ioi t, f x) := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 hv.ne',
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 v x)]
    simp only [gaussianPDFReal, sub_zero]
    exact integral_const_mul _ _
  have hcoeff : c * ((v : ℝ)/t*f t) =
      Real.sqrt (v : ℝ) / (Real.sqrt (2*Real.pi)*t) * f t := by
    rw [show c = (Real.sqrt (2*Real.pi)*Real.sqrt (v : ℝ))⁻¹ by
      dsimp [c]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]]
    field_simp
    rw [Real.sq_sqrt hv'.le]
  obtain ⟨hl, hu⟩ := gaussian_integral_mills hv' ht
  rw [hmeasure, ← hcoeff]
  exact ⟨by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (by dsimp [c]; positivity),
    mul_le_mul_of_nonneg_left hu (by dsimp [c]; positivity)⟩

/-- All lattice field coordinates satisfy the same two-sided Mills bounds. -/
theorem lattice_site_mills {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (x : Lattice d) {t : ℝ} (ht : 0 < t) :
    let b := Real.sqrt (variance d) / (Real.sqrt (2*Real.pi)*t) *
      Real.exp (-t^2/(2*variance d))
    (1-variance d/t^2)*b ≤ prob P {ω | t < ω x} ∧ prob P {ω | t < ω x} ≤ b := by
  have hX := hP.gaussian.hasGaussianLaw_eval x
  have hv := variance_pos hd
  have hvar : Var[fun ω : Lattice d → ℝ => ω x; P.toMeasure] = variance d := by
    rw [variance_eq_integral hX.aemeasurable, hP.centered]
    simpa [sq, sub_zero] using hP.covariance x x
  have hmap : P.toMeasure.map (fun ω : Lattice d → ℝ => ω x) =
      gaussianReal 0 (variance d).toNNReal := by
    rw [hX.map_eq_gaussianReal, hP.centered, hvar]
  have hp : prob P {ω | t < ω x} = (gaussianReal 0 (variance d).toNNReal).real (Ioi t) := by
    rw [← hmap, map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi]
    rfl
  have hnn : 0 < (variance d).toNNReal := Real.toNNReal_pos.mpr hv
  simpa only [Real.coe_toNNReal _ hv.le, hp] using (gaussianReal_mills hnn ht)

/-- Exact expansion underlying the normalized one-site tail. Both
remainders vanish as the number of sites tends to infinity. -/
theorem lattice_threshold_exponent (hd : 3 ≤ d) (z : ℝ) :
    ∀ᶠ n : ℕ+ in atTop,
      let L := Real.log (((n : ℕ) : ℝ)^d)
      let c := Real.log L + Real.log (4*Real.pi)
      threshold d n z ^ 2 / (2*variance d) =
        L - c/2 + z + c^2/(16*L) + (scale d n*z)^2/(2*variance d) := by
  filter_upwards [centering_pos hd, (tendsto_log_size hd).eventually (eventually_gt_atTop 0)]
    with n hc hL
  let L := Real.log (((n : ℕ) : ℝ)^d)
  let s := Real.sqrt (2*L)
  let c := Real.log L + Real.log (4*Real.pi)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos zero_lt_two hL)
  have hv := variance_pos hd
  have hs2 : s^2 = 2*L := Real.sq_sqrt (by positivity)
  have hcenter : centering d n ^ 2 = variance d * (2*L-c+c^2/(8*L)) := by
    change (Real.sqrt (variance d)*(s-c/(2*s)))^2 = _
    rw [mul_pow, Real.sq_sqrt hv.le]
    congr 1
    calc
      _ = s^2 - c + c^2/(4*s^2) := by field_simp; ring
      _ = _ := by rw [hs2]; ring
  have hcross : (scale d n*z) * centering d n = variance d*z := by
    rw [scale, mul_right_comm, div_mul_cancel₀ _ hc.ne']
  change (scale d n*z + centering d n)^2/(2*variance d) =
    L - c/2 + z + c^2/(16*L) + (scale d n*z)^2/(2*variance d)
  rw [add_sq, hcenter, mul_assoc 2, hcross, add_div, add_div]
  field_simp [show L ≠ 0 from hL.ne']
  ring

theorem threshold_mills_prefactor {d : ℕ} (hd : 3 ≤ d) (z : ℝ) :
    Tendsto (fun n : ℕ+ =>
      ((n : ℕ) : ℝ)^d *
        (Real.sqrt (variance d) / (Real.sqrt (2*Real.pi)*threshold d n z) *
          Real.exp (-(threshold d n z)^2/(2*variance d))))
      atTop (𝓝 (Real.exp (-z))) := by
  let v := variance d
  let L (n : ℕ+) := Real.log (((n : ℕ) : ℝ)^d)
  let c (n : ℕ+) := Real.log (L n) + Real.log (4*Real.pi)
  let t (n : ℕ+) := threshold d n z
  let s (n : ℕ+) := Real.sqrt (2*L n)
  let E (n : ℕ+) := (c n)^2/(16*L n) + (scale d n*z)^2/(2*v)
  have hv : 0 < v := variance_pos hd
  have hL : Tendsto L atTop atTop := tendsto_log_size hd
  have hpos := hL.eventually (eventually_gt_atTop 0)
  have hhalf : Tendsto (fun n => (L n)^(1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hL
  have hc : Tendsto (fun n => c n / Real.sqrt (L n)) atTop (𝓝 0) := by
    have h₁ := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp hL
    have h₂ := (tendsto_inv_atTop_zero.comp hhalf).const_mul (Real.log (4*Real.pi))
    rw [mul_zero] at h₂
    convert h₁.add h₂ using 1
    · funext n
      simp [c, Real.sqrt_eq_rpow, div_eq_mul_inv, add_mul]
    · simp
  have hcinv : Tendsto (fun n => c n / L n) atTop (𝓝 0) := by
    have hh := hc.mul (tendsto_inv_atTop_zero.comp hhalf)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with n hn
    simp only [Function.comp_apply, ← Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hn.le, ← div_eq_mul_inv]
  have hscale : Tendsto (fun n => (scale d n)^2) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp hL).const_mul (2*v)
    rw [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [scale_sq_bounds hd] with n hn
      exact hn.2.trans_eq (div_eq_mul_inv _ _)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h₁ := (hc.pow 2).div_const 16
    have h₂ := (hscale.mul_const (z^2)).div_const (2*v)
    have hh := h₁.add h₂
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, add_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with n hn
    simp only [E, div_pow, Real.sq_sqrt hn.le, mul_pow]
    ring
  have hratio : Tendsto (fun n => (t n)^2/(2*v*L n)) atTop (𝓝 1) := by
    have hLinv := tendsto_inv_atTop_zero.comp hL
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcinv.div_const 2)).add
      ((hLinv.const_mul z).add (hE.mul hLinv))
    simp only [zero_div, sub_zero, mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [lattice_threshold_exponent hd z, hpos] with n hn hnpos
    change (t n)^2/(2*v) = L n - c n/2 + z + (c n)^2/(16*L n) +
      (scale d n*z)^2/(2*v) at hn
    rw [show (t n)^2/(2*v*L n) = ((t n)^2/(2*v))/L n by ring, hn]
    dsimp only [Function.comp_apply, E]
    field_simp [hnpos.ne']
    ring
  have hroot : Tendsto (fun n => (Real.sqrt v * s n) / t n) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).inv₀
      (show Real.sqrt (1 : ℝ) ≠ 0 by simp)
    simp only [Real.sqrt_one, inv_one] at h
    apply h.congr'
    filter_upwards [threshold_pos hd z, hpos] with n htn hLn
    change (Real.sqrt ((t n)^2/(2*v*L n)))⁻¹ = _
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos htn, inv_div]
    congr 1
    rw [show 2*v*L n = v*(2*L n) by ring, Real.sqrt_mul hv.le]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := -z)).sub hE)
  simp only [sub_zero] at hexp
  have h := hroot.mul hexp
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [lattice_threshold_exponent hd z, hpos, threshold_pos hd z] with n hh hLn ht
  have hN : 0 < (((n : ℕ) : ℝ)^d) := by positivity
  have hs : 0 < s n := Real.sqrt_pos.mpr (by positivity)
  have hπ : 0 < Real.sqrt (2*Real.pi) := by positivity
  change (t n)^2/(2*v) = L n - c n/2 + z + (c n)^2/(16*L n) +
    (scale d n*z)^2/(2*v) at hh
  change Real.sqrt v * s n / t n * Real.exp (-z-E n) =
    (((n : ℕ) : ℝ)^d) * (Real.sqrt v / (Real.sqrt (2*Real.pi)*t n) *
      Real.exp (-(t n)^2/(2*v)))
  have hcorr : Real.exp (c n/2) = Real.sqrt (2*Real.pi) * s n := by
    have hlogSqrt (a : ℝ) (ha : 0 < a) : Real.exp (Real.log a / 2) = Real.sqrt a := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
      congr 1
      ring
    dsimp only [c, s]
    rw [add_div, Real.exp_add, hlogSqrt _ hLn, hlogSqrt _ (by positivity),
      ← Real.sqrt_mul hLn.le, ← Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
    congr 1
    ring
  rw [neg_div, hh, show -(L n-c n/2+z+(c n)^2/(16*L n)+(scale d n*z)^2/(2*v)) =
    -L n + c n/2 + (-z-E n) by dsimp [E]; ring, Real.exp_add, Real.exp_add, hcorr,
    Real.exp_neg, Real.exp_log hN]
  field_simp

theorem threshold_mills_correction {d : ℕ} (hd : 3 ≤ d) (z : ℝ) :
    Tendsto (fun n : ℕ+ => variance d / (threshold d n z)^2) atTop (𝓝 0) := by
  let L (n : ℕ+) := Real.log (((n : ℕ) : ℝ)^d)
  have hL : Tendsto L atTop atTop := tendsto_log_size hd
  have hv := variance_pos hd
  have ht := (tendsto_inv_atTop_zero.comp hL).const_mul 8
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => div_nonneg hv.le (sq_nonneg _)
  · filter_upwards [centering_sq_bounds hd, scale_sq_bounds hd, threshold_pos hd z,
      hL.eventually (eventually_ge_atTop (max 16 (z^2)))] with n hb ha htn hn
    have hz := (le_max_right _ _).trans hn
    have h16 := (le_max_left _ _).trans hn
    have hLp : 0 < L n := by linarith
    have hsmall : (scale d n*z)^2 ≤ 2*variance d := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans
        ((le_div_iff₀ hLp).mp ha.2)
    have hbig : (centering d n)^2 ≤
        2*(threshold d n z)^2 + 2*(scale d n*z)^2 := by
      unfold threshold
      nlinarith only [sq_nonneg (centering d n + 2*(scale d n*z))]
    have hlower : variance d * L n / 8 ≤ (threshold d n z)^2 := by
      nlinarith only [hb.1, hsmall, hbig,
        mul_le_mul_of_nonneg_left h16 hv.le]
    change variance d / (threshold d n z)^2 ≤ 8 * (L n)⁻¹
    rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos htn) hLp]
    linarith only [hlower]

/-- The normalized one-site exceedance probability tends to exp(−z),
including when the site depends on the side length. -/
theorem lattice_site_exceedance_limit {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (x : ℕ+ → Lattice d) (z : ℝ) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)^d *
      prob P {ω | threshold d n z < ω (x n)}) atTop (𝓝 (Real.exp (-z))) := by
  have hu := threshold_mills_prefactor hd z
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub (threshold_mills_correction hd z)).mul hu
  simp only [sub_zero, one_mul] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [threshold_pos hd z] with n hn
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lattice_site_mills hd hP (x n) hn).1 (by positivity)
  · filter_upwards [threshold_pos hd z] with n hn
    exact mul_le_mul_of_nonneg_left (lattice_site_mills hd hP (x n) hn).2 (by positivity)

/-- The normalized probability of a height interval is the difference
of the two one-site exceedance probabilities. -/
theorem lattice_site_interval_limit {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (x : ℕ+ → Lattice d)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)^d *
      prob P {ω | mark d n (ω (x n)) ∈ Ioc a b}) atTop
      (𝓝 (Real.exp (-a) - Real.exp (-b))) := by
  have h := (lattice_site_exceedance_limit hd hP x a).sub
    (lattice_site_exceedance_limit hd hP x b)
  apply h.congr'
  filter_upwards [eventuallyPositiveScale d hd] with n hn
  let A := {ω : Lattice d → ℝ | threshold d n a < ω (x n)}
  let B := {ω : Lattice d → ℝ | threshold d n b < ω (x n)}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply _)
  have hBA : B ⊆ A := by
    intro ω hω
    change threshold d n b < ω (x n) at hω
    change threshold d n a < ω (x n)
    exact (add_le_add (mul_le_mul_of_nonneg_left hab hn.le) le_rfl).trans_lt hω
  have he : {ω : Lattice d → ℝ | mark d n (ω (x n)) ∈ Ioc a b} = sdiff A B := by
    ext ω
    change a < mark d n (ω (x n)) ∧ mark d n (ω (x n)) ≤ b ↔
      threshold d n a < ω (x n) ∧ ¬ threshold d n b < ω (x n)
    rw [not_lt, mark, lt_div_iff₀ hn, div_le_iff₀ hn, lt_sub_iff_add_lt, sub_le_iff_le_add]
    simp [threshold, mul_comm]
  rw [he, ← mul_sub]
  congr 1
  exact (measureReal_sdiff hBA hB (measure_ne_top _ _)).symm

/-- The coordinate pushforward is the same centered Gaussian at all sites. -/
theorem lattice_site_law {d : ℕ} {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (x : Lattice d) :
    P.toMeasure.map (fun ω : Lattice d → ℝ => ω x) =
      gaussianReal 0 (variance d).toNNReal := by
  have hX := hP.gaussian.hasGaussianLaw_eval x
  have hvar : Var[fun ω : Lattice d → ℝ => ω x; P.toMeasure] = variance d := by
    rw [variance_eq_integral hX.aemeasurable, hP.centered]
    simpa [sq] using hP.covariance x x
  rw [hX.map_eq_gaussianReal, hP.centered, hvar]

def cubeGridSites {d : ℕ} (n : ℕ+) (A : Set (Cube d)) : Finset (Torus d n) := by
  classical
  exact Finset.univ.filter (fun x => cubePosition x ∈ A)

/-- First moment for a spatial set and a measurable set of heights. The grid
density is separated from the common one-site Gaussian probability. -/
theorem lattice_spatial_height_firstMoment {d : ℕ} {n : ℕ+}
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) {A : Set (Cube d)}
    (hA : MeasurableSet A) {H : Set (WithTop ℝ)} (hH : MeasurableSet H) :
    (∫ ω, (zeta n ω).μ.real (A ×ˢ H) ∂P.toMeasure) =
      ((cubeGridSites n A).card : ℝ) *
        prob P {ω | (mark d n (ω 0) : WithTop ℝ) ∈ H} := by
  classical
  let S := cubeGridSites n A
  let U := A ×ˢ H
  let J (x : Torus d n) := {ω : Lattice d → ℝ | (mark d n (ω (liftSite x)) : WithTop ℝ) ∈ H}
  have hJ (x : Torus d n) : MeasurableSet (J x) :=
    (WithTop.measurable_coe.comp
      (show Measurable (fun ω : Lattice d → ℝ => mark d n (ω (liftSite x))) by
        unfold mark
        fun_prop)) hH
  have he (ω : Lattice d → ℝ) :
      (zeta n ω).μ.real U = ∑ x ∈ S, (J x).indicator (fun _ => (1 : ℝ)) ω := by
    simp only [zeta, PointMeasure.atoms, Measure.real, sum_apply]
    rw [ENNReal.toReal_sum]
    · simp only [S, cubeGridSites, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [Measure.dirac_apply' _ (hA.prod hH)]
      have hm : (cubePosition x, (mark d n (ω (liftSite x)) : WithTop ℝ)) ∈ U ↔
          cubePosition x ∈ A ∧ ω ∈ J x := by simp [U, J]
      by_cases hx : cubePosition x ∈ A
      · rw [ite_eq_left hx]
        by_cases hj : ω ∈ J x
        · rw [indicator_of_mem (hm.mpr ⟨hx,hj⟩), indicator_of_mem hj]
          exact ENNReal.toReal_one
        · rw [indicator_of_notMem (fun h => hj (hm.mp h).2), indicator_of_notMem hj]
          exact ENNReal.toReal_zero
      · rw [ite_eq_right hx, indicator_of_notMem (fun h => hx (hm.mp h).1)]
        exact ENNReal.toReal_zero
    · intro x hx
      exact measure_ne_top (Measure.dirac _) _
  have hprob (x : Torus d n) : prob P (J x) = prob P {ω | (mark d n (ω 0) : WithTop ℝ) ∈ H} := by
    let R := (fun u : ℝ => (mark d n u : WithTop ℝ)) ⁻¹' H
    have hR : MeasurableSet R :=
      (WithTop.measurable_coe.comp (show Measurable (mark d n) by unfold mark; fun_prop)) hH
    change P.toMeasure.real ((fun ω : Lattice d → ℝ => ω (liftSite x)) ⁻¹' R) =
      P.toMeasure.real ((fun ω : Lattice d → ℝ => ω 0) ⁻¹' R)
    have eval (y : Lattice d) :
        P.toMeasure.real ((fun ω : Lattice d → ℝ => ω y) ⁻¹' R) =
          (gaussianReal 0 (variance d).toNNReal).real R := by
      rw [← map_measureReal_apply_of_aemeasurable (measurable_pi_apply (X := fun _ : Lattice d => ℝ) y).aemeasurable hR,
        lattice_site_law hP y]
    rw [eval, eval]
  change (∫ ω, (zeta n ω).μ.real U ∂P.toMeasure) = _
  simp_rw [he]
  rw [integral_finsetSum S (fun x _ => (integrable_const _).indicator (hJ x))]
  simp_rw [integral_indicator_const (1 : ℝ) (hJ _), smul_eq_mul, mul_one]
  change ∑ x ∈ S, prob P (J x) = _
  simp [hprob, S]


theorem lattice_rectangle_firstMoment {d : ℕ} {n : ℕ+}
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) {A : Set (Cube d)}
    (hA : MeasurableSet A) (a b : ℝ) :
    (∫ ω, (zeta n ω).μ.real (A ×ˢ Ioc (a : WithTop ℝ) (b : WithTop ℝ)) ∂P.toMeasure) =
      ((cubeGridSites n A).card : ℝ) * prob P {ω | mark d n (ω 0) ∈ Ioc a b} := by
  simpa using lattice_spatial_height_firstMoment hP hA
    (measurableSet_Ioc (a := (a : WithTop ℝ)) (b := (b : WithTop ℝ)))

/-- The expected rectangle counts converge once its spatial grid
density converges. This is the first-moment calculation in (9)–(10). -/
theorem lattice_rectangle_firstMoment_limit {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) {A : Set (Cube d)}
    (hA : MeasurableSet A) {a b : ℝ} (hab : a ≤ b)
    (hgrid : Tendsto (fun n : ℕ+ => ((cubeGridSites n A).card : ℝ) / ((n : ℕ) : ℝ)^d)
      atTop (𝓝 ((volume : Measure (Cube d)).real A))) :
    Tendsto (fun n : ℕ+ =>
      ∫ ω, (zeta n ω).μ.real (A ×ˢ Ioc (a : WithTop ℝ) (b : WithTop ℝ)) ∂P.toMeasure)
      atTop (𝓝 ((volume : Measure (Cube d)).real A * (Real.exp (-a) - Real.exp (-b)))) := by
  apply (hgrid.mul (lattice_site_interval_limit hd hP (fun _ => 0) hab)).congr'
  filter_upwards with n
  rw [lattice_rectangle_firstMoment hP hA]
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ)^d := by positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']

end ZeroAverageGFF
