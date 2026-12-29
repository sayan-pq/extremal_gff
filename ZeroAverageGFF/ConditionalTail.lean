module
public import ZeroAverageGFF.LatticeConditional

/-! # Gaussian tail comparison under the conditional shift -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace ZeroAverageGFF

def gaussianTail (v t : ℝ) : ℝ :=
  (gaussianReal 0 v.toNNReal).real (Ioi t)

def gaussianMillsMain (v t : ℝ) : ℝ :=
  Real.sqrt v / (Real.sqrt (2*Real.pi)*t) * Real.exp (-t^2/(2*v))

theorem gaussianTail_mills {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    (1-v/t^2)*gaussianMillsMain v t ≤ gaussianTail v t ∧
      gaussianTail v t ≤ gaussianMillsMain v t := by
  simpa only [gaussianTail, gaussianMillsMain, Real.coe_toNNReal _ hv.le] using
    (gaussianReal_mills (Real.toNNReal_pos.mpr hv) ht)

private theorem gaussianMillsMain_shift {v w t m : ℝ}
    (hv : 0 < v) (hw : 0 < w) (ht : 0 < t) (htm : 0 < t-m) :
    gaussianMillsMain w (t-m) = gaussianMillsMain v t *
      (Real.sqrt w / Real.sqrt v * (t/(t-m)) *
        Real.exp ((t^2*(w-v) + v*(2*t*m-m^2))/(2*v*w))) := by
  have hπ : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hsv := Real.sqrt_pos.mpr hv
  unfold gaussianMillsMain
  have he : -t^2/(2*v) + (t^2*(w-v) + v*(2*t*m-m^2))/(2*v*w) =
      -(t-m)^2/(2*w) := by
    field_simp [hv.ne',hw.ne']
    ring
  have hf := congrArg Real.exp he
  rw [Real.exp_add] at hf
  rw [← hf]
  field_simp

/-- A shift of size o(1/t) and a variance perturbation of size o(1/t²)
preserve the normalized Gaussian tail, via the two Mills bounds. -/
theorem gaussianTail_perturbed_limit {ι : Type} {l : Filter ι}
    {v a : ℝ} {u w m N : ι → ℝ}
    (hv : 0 < v) (hu : Tendsto u l atTop)
    (hw : Tendsto w l (𝓝 v)) (hm : Tendsto m l (𝓝 0))
    (hwm : Tendsto (fun i => (u i)^2*(w i-v)) l (𝓝 0))
    (hum : Tendsto (fun i => u i*m i) l (𝓝 0))
    (hN : ∀ᶠ i in l, 0 ≤ N i)
    (hmain : Tendsto (fun i => N i * gaussianMillsMain v (u i)) l (𝓝 a)) :
    Tendsto (fun i => N i * gaussianTail (w i) (u i-m i)) l (𝓝 a) := by
  have hu' : Tendsto (fun i => u i-m i) l atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [hu.eventually (eventually_ge_atTop (b+1)),
        hm.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi hi'
      linarith only [hi,hi']
  have hwpos := hw.eventually (eventually_gt_nhds hv)
  have hup := hu.eventually (eventually_gt_atTop 0)
  have hup' := hu'.eventually (eventually_gt_atTop 0)
  have hratio : Tendsto (fun i => u i/(u i-m i)) l (𝓝 1) := by
    have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hm.mul (tendsto_inv_atTop_zero.comp hu))).inv₀
      (show 1-0*(0 : ℝ) ≠ 0 by norm_num)
    simp only [mul_zero, sub_zero, inv_one] at h'
    apply h'.congr'
    filter_upwards [hup,hup'] with i hi hi'
    change (1-m i*(u i)⁻¹)⁻¹ = u i/(u i-m i)
    field_simp [hi.ne',hi'.ne']
  have hroot : Tendsto (fun i => Real.sqrt (w i)/Real.sqrt v) l (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hw).div_const (Real.sqrt v)
    simpa [Function.comp_def, div_self (Real.sqrt_pos.mpr hv).ne'] using h
  have hexp : Tendsto (fun i =>
      (u i^2*(w i-v) + v*(2*u i*m i-m i^2))/(2*v*w i)) l (𝓝 0) := by
    have h := (hwm.add (((hum.const_mul 2).sub (hm.pow 2)).const_mul v)).div
      (hw.const_mul (2*v)) (by positivity)
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, zero_div] at h
    change Tendsto (fun i => (u i^2*(w i-v)+v*(2*(u i*m i)-m i^2))/(2*v*w i))
      l (𝓝 0) at h
    simpa [mul_assoc] using h
  have hexp' := Real.continuous_exp.continuousAt.tendsto.comp hexp
  rw [Real.exp_zero] at hexp'
  have hmain' : Tendsto (fun i => N i * gaussianMillsMain (w i) (u i-m i)) l (𝓝 a) := by
    have h := hmain.mul ((hroot.mul hratio).mul hexp')
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [hwpos,hup,hup'] with i hiw hiu him
    rw [gaussianMillsMain_shift hv hiw hiu him, mul_assoc]
    rfl
  have hcorr : Tendsto (fun i => w i/(u i-m i)^2) l (𝓝 0) := by
    have hh := hw.mul (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hu'))
    simpa [Function.comp_def, div_eq_mul_inv] using hh
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub hcorr).mul hmain'
  simp only [sub_zero,one_mul] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hmain'
  · filter_upwards [hwpos,hup',hN] with i hiw hiu hiN
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left (gaussianTail_mills hiw hiu).1 hiN
  · filter_upwards [hwpos,hup',hN] with i hiw hiu hiN
    exact mul_le_mul_of_nonneg_left (gaussianTail_mills hiw hiu).2 hiN

private theorem gaussianTail_standardize {v : ℝ} (hv : 0 < v) (t : ℝ) :
    gaussianTail v t = gaussianTail 1 (t/Real.sqrt v) := by
  have hs := Real.sqrt_pos.mpr hv
  have hm : (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  unfold gaussianTail
  rw [Real.toNNReal_one, ← hm,
    map_measureReal_apply_of_aemeasurable (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simpa only [Set.mem_preimage, Set.mem_Ioi, mul_comm (Real.sqrt v) x] using (div_lt_iff₀ hs).symm

theorem gaussianTail_mono_variance_threshold {v w a b : ℝ}
    (hv : 0 < v) (hvw : v ≤ w) (ha : 0 ≤ a) (hab : b ≤ a) :
    gaussianTail v a ≤ gaussianTail w b := by
  have hw := hv.trans_le hvw
  rw [gaussianTail_standardize hv, gaussianTail_standardize hw]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  apply Ioi_subset_Ioi
  exact (div_le_div_of_nonneg_right hab (Real.sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left ha (Real.sqrt_pos.mpr hv) (Real.sqrt_le_sqrt hvw))

/-- Uniform comparison on the small-shift event. The two deterministic
envelopes have the same normalized tail limit as the unconditioned law. -/
theorem gaussianTail_perturbed_uniform {ι : Type} {l : Filter ι}
    {v a : ℝ} {u e s N : ι → ℝ}
    (hv : 0 < v) (hu : Tendsto u l atTop)
    (he : Tendsto e l (𝓝 0)) (hs : Tendsto s l (𝓝 0))
    (hue : Tendsto (fun i => (u i)^2*e i) l (𝓝 0))
    (hus : Tendsto (fun i => u i*s i) l (𝓝 0))
    (hN : ∀ᶠ i in l, 0 ≤ N i)
    (hm : Tendsto (fun i => N i * gaussianMillsMain v (u i)) l (𝓝 a)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ w m : ℝ, v-e i ≤ w → w ≤ v → |m| ≤ s i →
      |N i * (gaussianTail w (u i-m) - gaussianTail v (u i))| ≤ ε := by
  have hlow := gaussianTail_perturbed_limit hv hu
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := v)).sub he)
    (by simpa only [neg_zero] using hs.neg)
    (w := fun i => v-e i) (m := fun i => -s i)
    (by simpa [sub_sub_cancel_left, mul_neg] using hue.neg)
    (by simpa [mul_neg] using hus.neg) hN hm
  have hhigh := gaussianTail_perturbed_limit hv hu tendsto_const_nhds hs
    (w := fun _ => v) (m := s) (by simpa using (tendsto_const_nhds (x := (0 : ℝ)))) hus hN hm
  have hbase := gaussianTail_perturbed_limit hv hu tendsto_const_nhds tendsto_const_nhds
    (w := fun _ => v) (m := fun _ => 0) (by simpa using (tendsto_const_nhds (x := (0 : ℝ))))
    (by simpa using (tendsto_const_nhds (x := (0 : ℝ)))) hN hm
  simp only [sub_zero] at hbase
  have hl : Tendsto (fun i => N i * gaussianTail v (u i) -
      N i * gaussianTail (v-e i) (u i+s i)) l (𝓝 0) := by
    simpa only [sub_neg_eq_add,sub_self] using hbase.sub hlow
  have hh : Tendsto (fun i => N i * gaussianTail v (u i-s i) -
      N i * gaussianTail v (u i)) l (𝓝 0) := by
    simpa only [sub_self] using hhigh.sub hbase
  have hep : ∀ᶠ i in l, 0 < v-e i :=
    ((tendsto_const_nhds (x := v)).sub he).eventually (eventually_gt_nhds (by simpa using hv))
  intro ε hε
  filter_upwards [hl.eventually (eventually_le_nhds hε), hh.eventually (eventually_le_nhds hε),
    hep, hu.eventually (eventually_ge_atTop 1),
    hs.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)), hN] with i hlo hhi hei hui hsi hNi
  intro w m hw₁ hw₂ hms
  have hm' := abs_le.mp hms
  have hu₁ : gaussianTail (v-e i) (u i+s i) ≤ gaussianTail w (u i-m) :=
    gaussianTail_mono_variance_threshold hei hw₁
      (by linarith only [hui, (abs_nonneg m).trans hms]) (by linarith only [hm'.1])
  have hu₂ : gaussianTail w (u i-m) ≤ gaussianTail v (u i-s i) :=
    gaussianTail_mono_variance_threshold (hei.trans_le hw₁) hw₂
      (by linarith only [hui,hsi,hm'.2]) (by linarith only [hm'.2])
  rw [mul_sub, abs_le]
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_left hu₁ hNi]
  · linarith only [hhi, mul_le_mul_of_nonneg_left hu₂ hNi]

private theorem threshold_sq_lower_log {d : ℕ} (hd : 3 ≤ d) (z : ℝ) :
    ∀ᶠ n : ℕ+ in atTop,
      variance d * Real.log (((n : ℕ) : ℝ)^d) / 8 ≤ threshold d n z ^ 2 := by
  let L (n : ℕ+) := Real.log (((n : ℕ) : ℝ)^d)
  have hL : Tendsto L atTop atTop := tendsto_log_size hd
  have hv := variance_pos hd
  filter_upwards [centering_sq_bounds hd, scale_sq_bounds hd,
    hL.eventually (eventually_ge_atTop (max 16 (z^2)))] with n hb ha hn
  have hLp : 0 < L n := by linarith only [(le_max_left _ _).trans hn]
  have hsmall : (scale d n*z)^2 ≤ 2*variance d := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hn) (sq_nonneg _)).trans
      ((le_div_iff₀ hLp).mp ha.2)
  have hbig : (centering d n)^2 ≤
      2*(threshold d n z)^2 + 2*(scale d n*z)^2 := by
    unfold threshold
    nlinarith only [sq_nonneg (centering d n + 2*(scale d n*z))]
  nlinarith only [hb.1,hsmall,hbig,
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hn) hv.le]

private theorem tendsto_threshold_atTop {d : ℕ} (hd : 3 ≤ d) (z : ℝ) :
    Tendsto (fun n : ℕ+ => threshold d n z) atTop atTop := by
  have hv := variance_pos hd
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [threshold_pos hd z, threshold_sq_lower_log hd z,
    (tendsto_log_size hd).eventually (eventually_ge_atTop (8*a^2/variance d))]
    with n hp hl hL
  have hh := (div_le_iff₀ hv).mp hL
  nlinarith only [hl,hh,hp]

private theorem threshold_sq_upper_log {d : ℕ} (hd : 3 ≤ d) (z : ℝ) :
    ∀ᶠ n : ℕ+ in atTop,
      threshold d n z ^ 2 ≤ 8 * variance d * Real.log (((n : ℕ) : ℝ)^d) := by
  filter_upwards [threshold_sq_le hd z] with n hn
  rw [Real.log_pow]
  simpa only [mul_assoc] using hn

/-- Small shifts of size uₙ(z)^(−1−ε), with the variance loss from
distant conditioning, give a uniformly negligible normalized tail error. -/
theorem lattice_conditional_small_shift {d : ℕ} (hd : 3 ≤ d)
    (z a ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ+ in atTop, ∀ w m : ℝ,
      variance d - C / (Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε))^(d-2) ≤ w →
      w ≤ variance d → |m| ≤ (threshold d n z)^(-1-ε) →
      |((n : ℕ) : ℝ)^d *
        (gaussianTail w (threshold d n a-m) - gaussianTail (variance d) (threshold d n a))| ≤ δ := by
  let L (n : ℕ+) := Real.log (((n : ℕ) : ℝ)^d)
  let q := (2+2*ε)*((d : ℝ)-2)
  let e (n : ℕ+) := C/(L n)^q
  let s (n : ℕ+) := (threshold d n z)^(-1-ε)
  have hq : 1 < q := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [q]
    nlinarith [mul_nonneg hε.le (show 0 ≤ (d : ℝ)-3 by linarith)]
  have hL : Tendsto L atTop atTop := tendsto_log_size hd
  have hz := tendsto_threshold_atTop hd z
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (zero_lt_one.trans hq)).comp hL
    have h' := h.const_mul C
    rw [mul_zero] at h'
    apply h'.congr'
    filter_upwards [hL.eventually (eventually_ge_atTop 0)] with n hn
    simp [e, Real.rpow_neg hn, div_eq_mul_inv]
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1+ε by positivity)).comp hz
    change Tendsto (fun n : ℕ+ => (threshold d n z)^(-(1+ε))) atTop (𝓝 0) at h
    simpa only [s, show -1-ε = -(1+ε) by ring] using h
  have hue : Tendsto (fun n => (threshold d n a)^2*e n) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp hL).const_mul (8*variance d*C)
    rw [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [hL.eventually (eventually_ge_atTop 0)] with n hn
      exact mul_nonneg (sq_nonneg _) (div_nonneg hC (Real.rpow_nonneg hn _))
    · filter_upwards [threshold_sq_upper_log hd a,
        hL.eventually (eventually_gt_atTop 0)] with n hn hLn
      calc
        _ ≤ (8*variance d*L n)*(C/(L n)^q) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by
          change (8*variance d*L n)*(C/(L n)^q) = (8*variance d*C)*(L n)^(-(q-1))
          rw [show -(q-1) = 1-q by ring, Real.rpow_sub hLn, Real.rpow_one]
          ring
  have hus : Tendsto (fun n => threshold d n a*s n) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop hε).comp hz).const_mul 8
    rw [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [threshold_pos hd a, threshold_pos hd z] with n ha hz'
      exact mul_nonneg ha.le (Real.rpow_nonneg hz'.le _)
    · filter_upwards [threshold_sq_upper_log hd a, threshold_sq_lower_log hd z,
        threshold_pos hd z, threshold_pos hd a] with n ha hz₁ hz₂ ha₂
      have hle : threshold d n a ≤ 8*threshold d n z := by
        apply le_of_sq_le_sq _ (by positivity : 0 ≤ 8*threshold d n z)
        nlinarith only [ha,hz₁]
      apply (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hz₂.le _)).trans_eq
      change 8*threshold d n z * (threshold d n z)^(-1-ε) =
        8*(threshold d n z)^(-ε)
      rw [mul_assoc]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one (threshold d n z)]
      rw [← Real.rpow_add hz₂, show (1 : ℝ)+(-1-ε) = -ε by ring]
  have hmain := threshold_mills_prefactor hd a
  have hN : ∀ᶠ n : ℕ+ in atTop, 0 ≤ ((n : ℕ) : ℝ)^d :=
    Eventually.of_forall fun _ => by positivity
  intro δ hδ
  filter_upwards [gaussianTail_perturbed_uniform (variance_pos hd) (tendsto_threshold_atTop hd a)
      he hs hue hus hN hmain δ hδ,
      hL.eventually (eventually_ge_atTop 0)] with n hh hLn
  intro w m hw₁ hw₂ hm
  have he' : e n = C/(L n^(2+2*ε))^(d-2) := by
    dsimp only [e,q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLn, Nat.cast_sub (by omega)]
    norm_num
  exact hh w m (by rw [he']; exact hw₁) hw₂ hm

/-- The good-event part of the conditional exceedance error (16) is
uniformly o(1/N) over the sites in the dependence neighborhoods. -/
theorem lattice_conditional_exceedance_good_bound {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (z a ε : ℝ) (hε : 0 < ε)
    (I : (n : ℕ+) → Finset (Torus d n)) :
    ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ+ in atTop, ∀ x : Torus d n,
      let r := Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)
      let D := (I n \ latticeDependenceNeighbors (I n) x r).image liftSite
      let Y (ω : Lattice d → ℝ) (y : D) := ω y
      let H := {ω : Lattice d → ℝ | threshold d n a < ω (liftSite x)}
      ∀ᵐ ω ∂P.toMeasure, |distantAverage D (liftSite x) ω| ≤ (threshold d n z)^(-1-ε) →
        |((n : ℕ) : ℝ)^d *
          (P.toMeasure[H.indicator (fun _ => (1 : ℝ)) |
            MeasurableSpace.comap Y inferInstance] ω - prob P H)| ≤ δ := by
  classical
  obtain ⟨C,hC,hvar⟩ := latticeDependence_conditionalMean_variance hd
  intro δ hδ
  filter_upwards [lattice_conditional_small_shift hd z a ε C hε hC.le δ hδ,
    (tendsto_log_size hd).eventually (eventually_gt_atTop 0)] with n hn hL
  intro x
  dsimp only
  let r := Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)
  let D := (I n \ latticeDependenceNeighbors (I n) x r).image liftSite
  have hr : 0 < r := Real.rpow_pos_of_pos hL _
  obtain ⟨hx,hv⟩ := hvar hP (I n) x hr
  let v := variance d
  let w := v-Var[distantAverage D (liftSite x); P.toMeasure]
  have hw : w ≤ v := sub_le_self _ (variance_nonneg _ _)
  have hlow : v-C/r^(d-2) ≤ w := sub_le_sub_left hv _
  have hp : prob P {ω | threshold d n a < ω (liftSite x)} = gaussianTail v (threshold d n a) := by
    unfold gaussianTail
    rw [← lattice_site_law hP (liftSite x),
      map_measureReal_apply_of_aemeasurable (measurable_pi_apply _).aemeasurable measurableSet_Ioi]
    rfl
  filter_upwards [lattice_condExp_distant hd hP D hx (measurableSet_Ioi (a := threshold d n a))]
    with ω hω hgood
  change P.toMeasure[({ω : Lattice d → ℝ | threshold d n a < ω (liftSite x)}).indicator
      (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap (fun (ω : Lattice d → ℝ) (y : D) => ω y) inferInstance] ω = _ at hω
  rw [hω, hp, distantResidual_law hd hP D hx]
  have he : {t | t + distantAverage D (liftSite x) ω ∈ Ioi (threshold d n a)} =
      Ioi (threshold d n a - distantAverage D (liftSite x) ω) := by
    ext t
    change threshold d n a < t + distantAverage D (liftSite x) ω ↔
      threshold d n a - distantAverage D (liftSite x) ω < t
    exact sub_lt_iff_lt_add.symm
  rw [he]
  exact hn w (distantAverage D (liftSite x) ω) hlow hw hgood

noncomputable def latticeDistantSites {d : ℕ} {n : ℕ+}
    (I : Finset (Torus d n)) (x : Torus d n) (r : ℝ) : Finset (Lattice d) := by
  classical
  exact (I \ latticeDependenceNeighbors I x r).image liftSite

/-- The probability of the bad shift is eventually at most 2/N²,
uniformly in the site and the set of conditioning sites. -/
theorem lattice_conditional_large_shift_bound {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (z ε : ℝ) (hε : 0 < ε)
    (I : (n : ℕ+) → Finset (Torus d n)) :
    ∀ᶠ n : ℕ+ in atTop, ∀ x : Torus d n,
      let r := Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)
      let D := latticeDistantSites (I n) x r
      prob P {ω | (threshold d n z)^(-1-ε) < |distantAverage D (liftSite x) ω|} ≤
        2/(((n : ℕ) : ℝ)^d)^2 := by
  classical
  obtain ⟨C,hC,hTail⟩ := distantAverage_tail hd
  let v := variance d
  let K := (8*v)^(1+ε) * (2*C)
  have hv := variance_pos hd
  have hK : 0 < K := by dsimp [K,v]; positivity
  let L (n : ℕ+) := Real.log (((n : ℕ) : ℝ)^d)
  have hL : Tendsto L atTop atTop := tendsto_log_size hd
  have hLp := (tendsto_rpow_atTop hε).comp hL
  filter_upwards [threshold_pos hd z, threshold_sq_upper_log hd z,
    hL.eventually (eventually_ge_atTop 1), hLp.eventually (eventually_ge_atTop (2*K))] with n ht hu h₁ h₂
  intro x
  let r := (L n)^(2+2*ε)
  let D := latticeDistantSites (I n) x r
  let t := threshold d n z
  have hLpos : 0 < L n := zero_lt_one.trans_le h₁
  have hr : 1 ≤ r := Real.one_le_rpow h₁ (by positivity)
  have hx : liftSite x ∉ D := by
    rintro hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz
    have hyx := liftSite_injective he
    subst y
    obtain ⟨hx,hnot⟩ := Finset.mem_sdiff.mp hy
    apply hnot
    exact Finset.mem_filter.mpr ⟨hx,fun _ => by simp [zero_le_one.trans hr]⟩
  have hdist (y) (hy : y ∈ D) : r ≤ latticeDistance (liftSite x) y := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hwI,hwN⟩ := Finset.mem_sdiff.mp hw
    have hfar : ∃ i, r < |(liftSite w i : ℝ) - (liftSite x i : ℝ)| := by
      by_contra! hh
      exact hwN (Finset.mem_filter.mpr ⟨hwI,hh⟩)
    obtain ⟨i,hi⟩ := hfar
    apply hi.le.trans
    unfold latticeDistance
    rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j => ((liftSite x j : ℝ)-(liftSite w j : ℝ))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hden : 0 < 2*(C/r^(d-2)) := by positivity
  have hbase : (t^2)^(1+ε) ≤ (8*v*L n)^(1+ε) :=
    Real.rpow_le_rpow (sq_nonneg _) hu (by positivity)
  have hpow : (t^(-1-ε))^2 = ((t^2)^(1+ε))⁻¹ := by
    have ht' : 0 < t := ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht'.le, ← Real.rpow_natCast t,
      ← Real.rpow_mul ht'.le, ← Real.rpow_neg ht'.le]
    congr 1
    push_cast
    ring
  have hrpow : r ≤ r^(d-2) := by
    simpa only [pow_one] using pow_le_pow_right₀ hr (show 1 ≤ d-2 by omega)
  have hcomp : 2*L n ≤ (t^(-1-ε))^(2 : ℕ)/(2*(C/r^(d-2))) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, hpow]
    have ht' : 0 < t := ht
    calc
      _ ≤ (L n)^(1+ε)/K := by
        rw [Real.rpow_add hLpos, Real.rpow_one]
        apply (le_div_iff₀ hK).mpr
        exact (show 2*L n*K = L n*(2*K) by ring).le.trans
          (mul_le_mul_of_nonneg_left h₂ hLpos.le)
      _ = ((8*v*L n)^(1+ε))⁻¹ * r / (2*C) := by
        dsimp only [K,r]
        rw [Real.mul_rpow (by positivity : 0 ≤ 8*v) hLpos.le]
        field_simp
        rw [← Real.rpow_natCast (L n^(1+ε)), ← Real.rpow_mul hLpos.le]
        norm_num
      _ ≤ _ := by
        gcongr
  have hT := hTail hP D hx (u := t^(-1-ε)) (zero_lt_one.trans_le hr)
    (Real.rpow_nonneg (show 0 ≤ t from ht.le) (-1-ε)) hdist
  change prob P {ω | t^(-1-ε) < |distantAverage D (liftSite x) ω|} ≤
    2/(((n : ℕ) : ℝ)^d)^2
  calc
    _ ≤ prob P {ω | t^(-1-ε) ≤ |distantAverage D (liftSite x) ω|} :=
      measureReal_mono (fun ω h => show t^(-1-ε) ≤ |distantAverage D (liftSite x) ω| from le_of_lt h)
    _ ≤ _ := hT
    _ ≤ 2 * Real.exp (-(2*L n)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      rw [neg_div]
      exact neg_le_neg hcomp
    _ = _ := by
      have hN : 0 < ((n : ℕ) : ℝ)^d := by positivity
      rw [Real.exp_neg, show 2*L n = L n + L n from two_mul _, Real.exp_add]
      dsimp only [L]
      rw [Real.exp_log hN, ← sq, div_eq_mul_inv]

private theorem integral_abs_error_le_of_good {Ω : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {f : Ω → ℝ} (hf : Integrable f P.toMeasure)
    {G : Set Ω} (hG : MeasurableSet G) {b p : ℝ} (hb : 0 ≤ b)
    (hbad : ∀ᵐ ω ∂P.toMeasure, |f ω - p| ≤ 1)
    (hgood : ∀ᵐ ω ∂P.toMeasure, ω ∈ G → |f ω-p| ≤ b) :
    (∫ ω, |f ω-p| ∂P.toMeasure) ≤ b + prob P Gᶜ := by
  have hi : Integrable (fun ω => |f ω-p|) P.toMeasure := (hf.sub (integrable_const p)).abs
  have hconst : Integrable (fun _ : Ω => b) P.toMeasure := integrable_const b
  have hind : Integrable (Gᶜ.indicator (fun _ : Ω => (1 : ℝ))) P.toMeasure :=
    (integrable_const _).indicator hG.compl
  calc
    _ ≤ ∫ ω, b + Gᶜ.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P.toMeasure := by
      apply integral_mono_ae hi (hconst.add hind)
      filter_upwards [hbad,hgood] with ω hω hgω
      change |f ω-p| ≤ b + Gᶜ.indicator (fun _ => (1 : ℝ)) ω
      by_cases hw : ω ∈ G
      · rw [indicator_of_notMem (show ω ∉ Gᶜ from not_not_intro hw), add_zero]
        exact hgω hw
      · rw [indicator_of_mem (show ω ∈ Gᶜ from hw)]
        linarith only [hb,hω]
    _ = _ := by
      rw [integral_add hconst hind, integral_indicator_const (1 : ℝ) hG.compl]
      simp [prob]

private theorem condExp_indicator_abs_le_one {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {H : Set Ω} (hH : @MeasurableSet Ω m₀ H) :
    let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
    ∀ᵐ ω ∂μ, |μ[H.indicator (fun _ => (1 : ℝ)) | m] ω - μ.real H| ≤ 1 := by
  let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
  let f := H.indicator (fun _ : Ω => (1 : ℝ))
  change ∀ᵐ ω ∂μ, |μ[f | m] ω - μ.real H| ≤ 1
  have hi : Integrable f μ := (integrable_const _).indicator hH
  have h₀ : ∀ᵐ ω ∂μ, 0 ≤ μ[f | m] ω :=
    condExp_nonneg (Eventually.of_forall fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h₁ : ∀ᵐ ω ∂μ, μ[f | m] ω ≤ 1 := by
    have hh := condExp_mono (m := m) hi (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω => (indicator_le_self' (fun _ _ => zero_le_one) ω))
    rwa [condExp_const hm] at hh
  have hp₀ : 0 ≤ μ.real H := measureReal_nonneg
  have hp₁ : μ.real H ≤ 1 := measureReal_le_one
  filter_upwards [h₀,h₁] with ω h0 h1
  rw [abs_le]
  constructor <;> linarith only [h0,h1,hp₀,hp₁]

/-- The summed conditional exceedance error vanishes, as in (16).
The contribution on the large-shift event is bounded by 2/N. -/
theorem lattice_conditional_exceedance_error_tendsto_zero {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (z a ε : ℝ) (hε : 0 < ε)
    (I : (n : ℕ+) → Finset (Torus d n)) :
    Tendsto (fun n : ℕ+ =>
      ∑ x ∈ I n,
        let r := Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)
        let D := latticeDistantSites (I n) x r
        let Y (ω : Lattice d → ℝ) (y : D) := ω y
        let H := {ω : Lattice d → ℝ | threshold d n a < ω (liftSite x)}
        ∫ ω, |P.toMeasure[H.indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap Y inferInstance] ω - prob P H| ∂P.toMeasure)
      atTop (𝓝 0) := by
  classical
  let N (n : ℕ+) := ((n : ℕ) : ℝ)^d
  have hN : Tendsto N atTop atTop :=
    (tendsto_pow_atTop (show d ≠ 0 by omega)).comp tendsto_side
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hδ' : 0 < δ/2 := by positivity
  filter_upwards [lattice_conditional_exceedance_good_bound hd hP z a ε hε I (δ/2) hδ',
    lattice_conditional_large_shift_bound hd hP z ε hε I,
    hN.eventually (eventually_gt_atTop (4/δ))] with n hg hb hNlarge
  let r := Real.log (N n)^(2+2*ε)
  let shift := (threshold d n z)^(-1-ε)
  let F (x : Torus d n) :=
    let D := latticeDistantSites (I n) x r
    let Y (ω : Lattice d → ℝ) (y : D) := ω y
    let H := {ω : Lattice d → ℝ | threshold d n a < ω (liftSite x)}
    ∫ ω, |P.toMeasure[H.indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap Y inferInstance] ω - prob P H| ∂P.toMeasure
  have hNpos : 0 < N n := by dsimp [N]; positivity
  have hF (x : Torus d n) : F x ≤ (δ/2)/(N n) + 2/(N n)^2 := by
    let D := latticeDistantSites (I n) x r
    let Y (ω : Lattice d → ℝ) (y : D) := ω y
    let H := {ω : Lattice d → ℝ | threshold d n a < ω (liftSite x)}
    let G := {ω : Lattice d → ℝ | |distantAverage D (liftSite x) ω| ≤ shift}
    let f := P.toMeasure[H.indicator (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap Y inferInstance]
    have hm : MeasurableSpace.comap Y inferInstance ≤ inferInstanceAs (MeasurableSpace (Lattice d → ℝ)) :=
      (Measurable.of_eval fun y : D => measurable_pi_apply y.val).comap_le
    have hH : MeasurableSet H := measurableSet_lt measurable_const (measurable_pi_apply _)
    have hG : MeasurableSet G := measurableSet_le
      (continuous_abs.measurable.comp
        (Finset.measurable_sum D fun _ _ => measurable_const.mul (measurable_pi_apply _)))
      measurable_const
    have hgood : ∀ᵐ ω ∂P.toMeasure, ω ∈ G → |f ω - prob P H| ≤ (δ/2)/(N n) := by
      filter_upwards [hg x] with ω hω hGω
      have hh := hω hGω
      change |N n*(f ω - prob P H)| ≤ δ/2 at hh
      rw [abs_mul, abs_of_pos hNpos] at hh
      exact (le_div_iff₀ hNpos).mpr (by simpa only [mul_comm] using hh)
    have hbad : prob P Gᶜ ≤ 2/(N n)^2 := by
      change prob P {ω | ¬ |distantAverage D (liftSite x) ω| ≤ shift} ≤ _
      simp only [not_le]
      exact hb x
    exact (integral_abs_error_le_of_good P integrable_condExp hG
      (by positivity) (condExp_indicator_abs_le_one P hm hH) hgood).trans
      (add_le_add le_rfl hbad)
  have hc₀ : 0 ≤ ∑ x ∈ I n, F x :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hcard : ((I n).card : ℝ) ≤ N n := by
    have h : (I n).card ≤ (n : ℕ)^d := by
      simpa [Torus, Fintype.card_fun] using Finset.card_le_univ (I n)
    dsimp [N]
    exact_mod_cast h
  change dist (∑ x ∈ I n, F x) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hc₀]
  calc
    _ ≤ ∑ _x ∈ I n, ((δ/2)/(N n) + 2/(N n)^2) := Finset.sum_le_sum fun x _ => hF x
    _ ≤ N n * ((δ/2)/(N n) + 2/(N n)^2) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = δ/2 + 2/N n := by field_simp
    _ < δ := by
      have he : 2 / N n < δ/2 := (div_lt_iff₀ hNpos).mpr (by
        have hh := (div_lt_iff₀ hδ).mp hNlarge
        linarith only [hh])
      linarith only [he]

/-- Passing to a coarser conditioning σ-algebra does not increase the
expected absolute error about a constant. -/
theorem integral_condExp_error_le_of_le {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {m₁ m₂ : MeasurableSpace Ω}
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) (f : Ω → ℝ) (c : ℝ) :
    let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
    (∫ ω, |μ[f | m₁] ω-c| ∂μ) ≤ ∫ ω, |μ[f | m₂] ω-c| ∂μ := by
  let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
  let g (ω : Ω) := μ[f | m₂] ω - c
  change (∫ ω, |μ[f | m₁] ω-c| ∂μ) ≤ ∫ ω, |g ω| ∂μ
  have he : μ[g | m₁] =ᵐ[μ] fun ω => μ[f | m₁] ω-c := by
    have hh := condExp_sub (m := m₁) (μ := μ)
      (f := μ[f | m₂]) (g := fun _ => c) integrable_condExp (integrable_const _)
    rw [condExp_const (h₁₂.trans h₂)] at hh
    exact hh.trans ((condExp_condExp_of_le (f := f) h₁₂ h₂).sub EventuallyEq.rfl)
  calc
    _ = ∫ ω, |μ[g | m₁] ω| ∂μ := integral_congr_ae (he.symm.mono fun _ h => congrArg abs h)
    _ ≤ _ := integral_abs_condExp_le (m := m₁) g

/-- Taking differences at the interval endpoints adds at most the sum of
their conditional exceedance errors. -/
theorem integral_condExp_sub_error_le {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (m : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : Integrable f (@ProbabilityMeasure.toMeasure Ω m₀ P))
    (hg : Integrable g (@ProbabilityMeasure.toMeasure Ω m₀ P)) (a b : ℝ) :
    let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
    (∫ ω, |μ[f-g | m] ω-(a-b)| ∂μ) ≤
      (∫ ω, |μ[f | m] ω-a| ∂μ) + (∫ ω, |μ[g | m] ω-b| ∂μ) := by
  let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
  have hi (u : Ω → ℝ) (c : ℝ) : Integrable (fun ω => |μ[u | m] ω-c|) μ :=
    (integrable_condExp.sub (integrable_const c)).abs
  change (∫ ω, |μ[f-g | m] ω-(a-b)| ∂μ) ≤ _
  rw [← integral_add (hi f a) (hi g b)]
  apply integral_mono_ae (hi (f-g) (a-b)) ((hi f a).add (hi g b))
  filter_upwards [condExp_sub hf hg m] with ω hω
  change |μ[f-g | m] ω-(a-b)| ≤ |μ[f | m] ω-a| + |μ[g | m] ω-b|
  change μ[f-g | m] ω = μ[f | m] ω - μ[g | m] ω at hω
  rw [hω, sub_sub_sub_comm]
  exact abs_sub _ _

/-- The error bound for a finite height interval, with conditioning on any
σ-algebra below that generated by the distant field vector. -/
theorem lattice_conditional_interval_error_tendsto_zero {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (z ε : ℝ) (hε : 0 < ε)
    (I : (n : ℕ+) → Finset (Torus d n)) (M : (n : ℕ+) → Torus d n →
      MeasurableSpace (Lattice d → ℝ))
    (hM : ∀ (n : ℕ+) (x : Torus d n),
      let r := Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)
      let D := latticeDistantSites (I n) x r
      M n x ≤ MeasurableSpace.comap (fun (ω : Lattice d → ℝ) (y : D) => ω y) inferInstance)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ+ => ∑ x ∈ I n,
      let H := {ω : Lattice d → ℝ | mark d n (ω (liftSite x)) ∈ Ioc a b}
      ∫ ω, |P.toMeasure[H.indicator (fun _ => (1 : ℝ)) | M n x] ω - prob P H| ∂P.toMeasure)
      atTop (𝓝 0) := by
  let E (n : ℕ+) (x : Torus d n) (c : ℝ) :=
    {ω : Lattice d → ℝ | threshold d n c < ω (liftSite x)}
  let K (n : ℕ+) (x : Torus d n) :=
    MeasurableSpace.comap (fun (ω : Lattice d → ℝ)
      (y : latticeDistantSites (I n) x (Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε))) => ω y)
      inferInstance
  let J (n : ℕ+) (x : Torus d n) (c : ℝ) :=
    ∫ ω, |P.toMeasure[(E n x c).indicator (fun _ => (1 : ℝ)) | K n x] ω -
      prob P (E n x c)| ∂P.toMeasure
  have ha : Tendsto (fun n => ∑ x ∈ I n, J n x a) atTop (𝓝 0) :=
    lattice_conditional_exceedance_error_tendsto_zero hd hP z a ε hε I
  have hb : Tendsto (fun n => ∑ x ∈ I n, J n x b) atTop (𝓝 0) :=
    lattice_conditional_exceedance_error_tendsto_zero hd hP z b ε hε I
  have hlim := ha.add hb
  rw [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [eventuallyPositiveScale d hd] with n hn
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    let H := {ω : Lattice d → ℝ | mark d n (ω (liftSite x)) ∈ Ioc a b}
    have hEm (c : ℝ) : MeasurableSet (E n x c) :=
      measurableSet_lt measurable_const (measurable_pi_apply _)
    have hsub : E n x b ⊆ E n x a := by
      intro ω hw
      have hh : threshold d n a ≤ threshold d n b :=
        add_le_add (mul_le_mul_of_nonneg_left hab hn.le) le_rfl
      exact hh.trans_lt hw
    have hH : H = sdiff (E n x a) (E n x b) := by
      ext ω
      change a < mark d n (ω (liftSite x)) ∧ mark d n (ω (liftSite x)) ≤ b ↔
        threshold d n a < ω (liftSite x) ∧ ¬ threshold d n b < ω (liftSite x)
      rw [not_lt, mark, lt_div_iff₀ hn, div_le_iff₀ hn, lt_sub_iff_add_lt, sub_le_iff_le_add]
      simp [threshold,mul_comm]
    have hI : H.indicator (fun _ => (1 : ℝ)) =
        (E n x a).indicator (fun _ => (1 : ℝ)) - (E n x b).indicator (fun _ => (1 : ℝ)) := by
      rw [hH, indicator_sdiff hsub]
    have hp : prob P H = prob P (E n x a) - prob P (E n x b) := by
      rw [hH]
      exact measureReal_sdiff hsub (hEm b) (measure_ne_top _ _)
    have hK : K n x ≤ inferInstanceAs (MeasurableSpace (Lattice d → ℝ)) :=
      (Measurable.of_eval fun _ => measurable_pi_apply _).comap_le
    change (∫ ω, |P.toMeasure[H.indicator (fun _ => (1 : ℝ)) | M n x] ω - prob P H|
      ∂P.toMeasure) ≤ _
    apply (integral_condExp_error_le_of_le P (hM n x) hK _ _).trans
    rw [hI,hp]
    exact integral_condExp_sub_error_le P (K n x) ((integrable_const _).indicator (hEm a))
      ((integrable_const _).indicator (hEm b)) _ _

end ZeroAverageGFF
