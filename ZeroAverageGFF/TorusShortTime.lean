module
public import ZeroAverageGFF.TorusSpectral
public import ZeroAverageGFF.LazyLattice
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Poisson truncation in the short-time Green integral -/

@[expose] public section
noncomputable section
open MeasureTheory Set Finset

namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-- The weight of (k) jumps in the rate-one Poissonization. -/
def poissonJumpWeight (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * t^k / (k.factorial : ℝ)

private theorem poissonJumpWeight_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonJumpWeight k t := by unfold poissonJumpWeight; positivity

theorem integral_poissonJumpWeight (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), poissonJumpWeight k t) = 1 := by
  have hg := Real.Gamma_eq_integral (show 0 < (k : ℝ)+1 by positivity)
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at hg
  have he : (∫ t in Ioi (0 : ℝ), poissonJumpWeight k t) =
      (∫ t in Ioi (0 : ℝ), t^k * Real.exp (-t)) / (k.factorial : ℝ) := by
    rw [← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by unfold poissonJumpWeight; ring
  have hmass : (∫ t in Ioi (0 : ℝ), t^k * Real.exp (-t)) = (k.factorial : ℝ) := by
    simpa only [Real.rpow_natCast, mul_comm] using hg.symm
  rw [he, hmass, div_self (by positivity)]

private theorem integrableOn_poissonJumpWeight (k : ℕ) :
    IntegrableOn (poissonJumpWeight k) (Ioi 0) := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (integral_poissonJumpWeight k))

/-- Exponential Markov bound for the Poisson jump count, at a cutoff
valid uniformly for all times up to (T). -/
theorem poissonJumpWeight_tail_le {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (K : ℕ) (hK : Real.exp 1 * T ≤ K) :
    (∑' j : ℕ, poissonJumpWeight (j+K) t) ≤ Real.exp (-T) := by
  let a (k : ℕ) := Real.exp (-t-(K : ℝ)) * (Real.exp 1*t)^k / (k.factorial : ℝ)
  have ha : Summable a := by
    simpa only [a, mul_div_assoc] using
      (Real.summable_pow_div_factorial (Real.exp 1*t)).mul_left (Real.exp (-t-(K : ℝ)))
  have ha0 (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hb (j : ℕ) : poissonJumpWeight (j+K) t ≤ a (j+K) := by
    unfold poissonJumpWeight a
    rw [mul_pow, ← Real.exp_natCast_mul, mul_one, ← mul_assoc, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsa := (summable_nat_add_iff K).mpr ha
  have hs := Summable.of_nonneg_of_le (fun j => poissonJumpWeight_nonneg (j+K) ht) hb hsa
  have hfull : (∑' k : ℕ, a k) = Real.exp (-t-(K : ℝ)+Real.exp 1*t) := by
    simp_rw [a, mul_div_assoc]
    rw [tsum_mul_left, ← congrFun NormedSpace.exp_eq_tsum_div (Real.exp 1*t),
      ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  calc
    _ ≤ ∑' j : ℕ, a (j+K) := hs.tsum_le_tsum hb hsa
    _ ≤ ∑' k : ℕ, a k := by
      rw [← ha.sum_add_tsum_nat_add K]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => ha0 _)
    _ ≤ _ := by
      rw [hfull, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left htT (show 0 ≤ Real.exp 1-1 from
        sub_nonneg.mpr (Real.one_le_exp (by norm_num)))
      nlinarith only [h, hK]

private theorem heatKernel_le_partial_poisson {T t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (K : ℕ) (hK : Real.exp 1*T ≤ K) (x y : Torus d n) :
    heatKernel t x y ≤ (∑ k ∈ range K, poissonJumpWeight k t * transition k x y) + Real.exp (-T) := by
  let f (k : ℕ) := poissonJumpWeight k t * transition k x y
  have hf : Summable f := heatKernel_summable t x y
  have hs0 : Summable (fun j : ℕ => poissonJumpWeight j t) := by
    simpa only [poissonJumpWeight, mul_div_assoc] using
      (Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))
  have hs : Summable (fun j : ℕ => poissonJumpWeight (j+K) t) :=
    (summable_nat_add_iff K).mpr hs0
  have hp (j : ℕ) : f (j+K) ≤ poissonJumpWeight (j+K) t :=
    mul_le_of_le_one_right (poissonJumpWeight_nonneg _ ht) (transition_le_one _ _ _)
  change (∑' j, f j) ≤ (∑ j ∈ range K, f j) + Real.exp (-T)
  rw [← hf.sum_add_tsum_nat_add K]
  exact add_le_add_right (((summable_nat_add_iff K).mpr hf).tsum_le_tsum hp hs |>.trans
    (poissonJumpWeight_tail_le ht htT K hK)) _

/-- Short-time part of the centered torus Green integral. Each retained
Poisson weight integrates to at most one. -/
theorem torus_heatKernel_short_integral {T : ℝ} (hT : 0 ≤ T)
    (K : ℕ) (hK : Real.exp 1*T ≤ K) (x y : Torus d n) :
    (∫ t in Ioc (0 : ℝ) T, |heatKernel t x y - 1 / ((n : ℕ) : ℝ)^d|) ≤
      (∑ k ∈ range K, transition k x y) +
      T*Real.exp (-T) + T/((n : ℕ) : ℝ)^d := by
  let V := ((n : ℕ) : ℝ)^d
  let f (t : ℝ) := |heatKernel t x y - 1/V|
  let g (t : ℝ) := (∑ k ∈ range K, poissonJumpWeight k t * transition k x y) +
    Real.exp (-T) + 1/V
  have hf : Continuous f := continuous_abs.comp
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_heatKernel t x y).continuousAt).sub continuous_const)
  have hg : Continuous g := by unfold g poissonJumpWeight; fun_prop
  have hc (h : ℝ → ℝ) (hh : Continuous h) : IntegrableOn h (Ioc (0 : ℝ) T) :=
    (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hfg (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) : f t ≤ g t := by
    unfold f g
    have hab := abs_sub (heatKernel t x y) (1/V)
    have hV : 0 ≤ 1/V := by dsimp [V]; positivity
    rw [abs_of_nonneg (heatKernel_nonneg ht.1.le x y), abs_of_nonneg hV] at hab
    exact hab.trans (add_le_add_left (heatKernel_le_partial_poisson ht.1.le ht.2 K hK x y) _)
  apply (setIntegral_mono_on (hc f hf) (hc g hg) measurableSet_Ioc hfg).trans
  have hi (k : ℕ) : IntegrableOn (fun t => poissonJumpWeight k t * transition k x y)
      (Ioc (0 : ℝ) T) :=
    IntegrableOn.mono_set ((integrableOn_poissonJumpWeight k).mul_const _) Ioc_subset_Ioi_self
  have hc' (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioc (0 : ℝ) T) := hc _ continuous_const
  have hs : IntegrableOn (fun t => ∑ k ∈ range K, poissonJumpWeight k t * transition k x y)
      (Ioc (0 : ℝ) T) := integrable_finsetSum _ (fun k _ => hi k)
  change (∫ t in Ioc (0 : ℝ) T, (∑ k ∈ range K, poissonJumpWeight k t * transition k x y) +
    Real.exp (-T) + 1/V) ≤ _
  have hs' : IntegrableOn (fun t => (∑ k ∈ range K, poissonJumpWeight k t * transition k x y) +
      Real.exp (-T)) (Ioc (0 : ℝ) T) := hs.add (hc' _)
  rw [integral_add hs' (hc' (1/V)), integral_add hs (hc' (Real.exp (-T))),
    integral_finsetSum _ (fun k _ => hi k)]
  simp only [integral_mul_const, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT]
  rw [show T*(1/V) = T/V by ring]
  apply add_le_add_left
  apply add_le_add_left
  apply sum_le_sum
  intro k _
  conv_rhs => rw [← one_mul (transition k x y)]
  apply mul_le_mul_of_nonneg_right _ (transition_nonneg _ _ _)
  rw [← integral_poissonJumpWeight k]
  exact setIntegral_mono_set (integrableOn_poissonJumpWeight k)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact poissonJumpWeight_nonneg k hu.le) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)


/-- The short- and long-time bounds with the mixing cutoff in the
torus Green-function proof. -/
theorem torusGreen_le_truncated_occupation (hd : 3 ≤ d) (x y : Torus d n) (K : ℕ)
    (hK : let gap : ℝ := 8/(d*((n : ℕ) : ℝ)^2)
          Real.exp 1*(Real.log (((n : ℕ) : ℝ)^d)/gap) ≤ K) :
    let V := ((n : ℕ) : ℝ)^d
    let gap : ℝ := 8/(d*((n : ℕ) : ℝ)^2)
    let T := Real.log V/gap
    |torusGreen x y| ≤ (∑ k ∈ range K, transition k x y) +
      T*Real.exp (-T) + T/V + 1/(gap*V) := by
  let V := ((n : ℕ) : ℝ)^d
  let gap : ℝ := 8/(d*((n : ℕ) : ℝ)^2)
  let T := Real.log V/gap
  let f (t : ℝ) := |heatKernel t x y-1/V|
  have hd0 : 0 < d := by omega
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hT : 0 ≤ T := div_nonneg (Real.log_nonneg (one_le_pow₀ hn)) hgap.le
  have hf : IntegrableOn f (Ioi 0) := ((torusHeatRelaxation d hd n x y).1).abs
  have hsub : Ioi T ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hT
  have hset : Ioi (0 : ℝ) \ Ioi T = Ioc 0 T := by
    ext t
    simp only [mem_sdiff, Set.mem_Ioi, not_lt, Set.mem_Ioc]
  have hsplit := setIntegral_sdiff measurableSet_Ioi hf hsub
  rw [hset] at hsplit
  change |torusGreen x y| ≤ _
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), f t := by
      simpa only [torusGreen, f, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
          (f := fun t => heatKernel t x y - 1/V))
    _ = (∫ t in Ioc (0 : ℝ) T, f t) + ∫ t in Ioi T, f t := by
      linarith only [hsplit]
    _ ≤ _ := add_le_add (torus_heatKernel_short_integral hT K hK x y)
      (torus_heatKernel_long_integral hd0 x y)


/-- Lattice concentration used for the far lifts in the short-time sum. -/
theorem lattice_transition_le_exp_distance (hd : 0 < d)
    {k : ℕ} (hk : 0 < k) (x y : Lattice d) :
    transition k x y ≤ Real.exp (-(latticeDistance x y)^2 / (2*d*(k : ℝ))) := by
  have hstep : lazyLatticeStep (d := d) 0 = step := by
    funext f x
    simp [lazyLatticeStep]
  simpa only [lazyLatticeTransition, hstep, transition] using
    (lazyLatticeTransition_le_exp_distance (e := 0) le_rfl (by norm_num) hd hk x y)


/-- For a far lift, a single exponential bound works for every time
before the Poisson cutoff. -/
theorem lattice_transition_far_before_cutoff (hd : 0 < d)
    {K : ℕ} (hK : 0 < K) {R : ℝ} (hR : 0 < R)
    (x y : Lattice d) (hxy : R ≤ latticeDistance x y) {k : ℕ} (hk : k ≤ K) :
    transition k x y ≤ Real.exp (-R^2/(2*d*(K : ℝ))) := by
  by_cases hk0 : k = 0
  · subst k
    have hne : x ≠ y := by
      rintro rfl
      simp [latticeDistance] at hxy
      linarith
    rw [transition_zero, ite_eq_right hne]
    exact (Real.exp_pos _).le
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hkle : (k : ℝ) ≤ K := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (lattice_transition_le_exp_distance hd (Nat.pos_of_ne_zero hk0) x y).trans
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hR.le hxy 2) (by positivity)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hkle (by positivity)))

end ZeroAverageGFF
