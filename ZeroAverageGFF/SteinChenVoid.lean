module
public import ZeroAverageGFF.ConditionalTail
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # The void-event estimate in the Stein–Chen argument -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology

namespace ZeroAverageGFF

/-- The Poisson Stein solution at k+1 for the test of zero counts. -/
def poissonVoidStein (rate : ℝ) (k : ℕ) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, t^k * Real.exp (-rate*t)

theorem poissonVoidStein_bounds {rate : ℝ} (hrate : 0 ≤ rate) (k : ℕ) :
    0 ≤ poissonVoidStein rate k ∧ poissonVoidStein rate k ≤ 1 := by
  have hcont : Continuous (fun t : ℝ => t^k * Real.exp (-rate*t)) := by fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le
  · calc
      _ ≤ ∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht =>
            (mul_le_mul (pow_le_one₀ ht.1 ht.2)
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) ht.1))
              (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp

theorem poissonVoidStein_equation (rate : ℝ) (k : ℕ) :
    rate * poissonVoidStein rate k - (k : ℝ) * poissonVoidStein rate (k-1) =
      (if k = 0 then 1 else 0) - Real.exp (-rate) := by
  have hf (j : ℕ) : Continuous (fun t : ℝ => t^j * Real.exp (-rate*t)) := by fun_prop
  have hder (t : ℝ) : HasDerivAt (fun u : ℝ => u^k * Real.exp (-rate*u))
      ((k : ℝ)*(t^(k-1)*Real.exp (-rate*t)) - rate*(t^k*Real.exp (-rate*t))) t := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-rate*u)) (-rate*Real.exp (-rate*t)) t := by
      have hh := (((hasDerivAt_id t).const_mul (-rate)).exp)
      change HasDerivAt (fun u : ℝ => Real.exp (-rate*u)) (Real.exp (-rate*t)*(-rate*1)) t at hh
      convert hh using 1
      ring
    have hh := ((hasDerivAt_id t).pow k).mul he
    change HasDerivAt (fun u : ℝ => u^k * Real.exp (-rate*u))
      ((k : ℝ)*t^(k-1)*1*Real.exp (-rate*t) + t^k*(-rate*Real.exp (-rate*t))) t at hh
    convert hh using 1
    ring
  let A (t : ℝ) := (k : ℝ)*(t^(k-1)*Real.exp (-rate*t))
  let B (t : ℝ) := rate*(t^k*Real.exp (-rate*t))
  have hA : IntervalIntegrable A volume 0 1 := ((hf (k-1)).const_mul _).intervalIntegrable _ _
  have hB : IntervalIntegrable B volume 0 1 := ((hf k).const_mul _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hder t) (hA.sub hB)
  change (∫ t in (0 : ℝ)..1, A t - B t) = _ at h
  rw [intervalIntegral.integral_sub hA hB] at h
  simp only [A, B, intervalIntegral.integral_const_mul, one_pow, mul_one, one_mul, mul_zero,
    Real.exp_zero, zero_pow_eq] at h
  unfold poissonVoidStein
  linarith only [h]

theorem poissonVoidStein_add_error {rate : ℝ} (hrate : 0 ≤ rate) (s t : ℕ) :
    |poissonVoidStein rate (s+t) - poissonVoidStein rate s| ≤ (t : ℝ) := by
  by_cases ht : t = 0
  · simp [ht]
  · have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := poissonVoidStein_bounds hrate (s+t)
    obtain ⟨h₃,h₄⟩ := poissonVoidStein_bounds hrate s
    constructor <;> linarith only [ht',h₁,h₂,h₃,h₄]

private theorem integrable_boundedReal {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (h : ∀ ω, |f ω| ≤ c) :
    Integrable f P.toMeasure :=
  (integrable_const c).mono' hf.aestronglyMeasurable (Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using h ω)

private theorem abs_integral_le_integral_of_bound {Ω : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {f g : Ω → ℝ} (hf : Integrable f P.toMeasure)
    (hg : Integrable g P.toMeasure) (h : ∀ᵐ ω ∂P.toMeasure, |f ω| ≤ g ω) :
    |∫ ω, f ω ∂P.toMeasure| ≤ ∫ ω, g ω ∂P.toMeasure :=
  (show |∫ ω, f ω ∂P.toMeasure| ≤ ∫ ω, |f ω| ∂P.toMeasure from by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f).trans
    (integral_mono_ae hf.abs hg h)

private theorem stein_conditional_term {Ω : Type} [m₀ : MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {g f : Ω → ℝ} (hg : @Measurable Ω ℝ m inferInstance g) (hb : ∀ ω, |g ω| ≤ 1)
    (hf : Integrable f (@ProbabilityMeasure.toMeasure Ω m₀ P)) :
    let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
    |∫ ω, g ω*f ω ∂μ| ≤ ∫ ω, |μ[f | m] ω| ∂μ := by
  let μ := @ProbabilityMeasure.toMeasure Ω m₀ P
  change |∫ ω, g ω*f ω ∂μ| ≤ _
  have hgm : @Measurable Ω ℝ m₀ inferInstance g := hg.mono hm le_rfl
  have hfg : Integrable (g*f) μ := hf.bdd_mul hgm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
  have hp := condExp_mul_of_stronglyMeasurable_left hg.stronglyMeasurable hfg hf
  have he : (∫ ω, g ω*f ω ∂μ) = ∫ ω, g ω*μ[f | m] ω ∂μ :=
    (integral_condExp (f := g*f) hm).symm.trans (integral_congr_ae hp)
  rw [he]
  apply @abs_integral_le_integral_of_bound Ω m₀ P
  · exact integrable_condExp.bdd_mul hgm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
  · exact integrable_condExp.abs
  · exact Eventually.of_forall fun ω => by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb ω)

/-- The scalar Stein–Chen estimate for the event that all Bernoulli
indicators vanish. The local terms are b₁, b₂ and b₃. -/
theorem steinChen_void_bound {Ω S : Type} [MeasurableSpace Ω] [DecidableEq S]
    (P : ProbabilityMeasure Ω) (I : Finset S) (B : S → Finset S)
    (X : S → Ω → ℕ) (hX : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ≤ 1)
    (hsub : ∀ i ∈ I, B i ⊆ I) (hself : ∀ i ∈ I, i ∈ B i)
    (M : S → MeasurableSpace Ω) (hM : ∀ i ∈ I, M i ≤ inferInstanceAs (MeasurableSpace Ω))
    (hfar : ∀ i ∈ I, @Measurable Ω ℕ (M i) inferInstance
      (fun ω => ∑ j ∈ I \ B i, X j ω)) :
    let p (i : S) := ∫ ω, (X i ω : ℝ) ∂P.toMeasure
    let rate := ∑ i ∈ I, p i
    |prob P {ω | (∑ i ∈ I, X i ω) = 0} - Real.exp (-rate)| ≤
      (∑ i ∈ I, ∑ j ∈ B i, p i*p j) +
      (∑ i ∈ I, ∑ j ∈ (B i).erase i, ∫ ω, (X i ω : ℝ)*(X j ω : ℝ) ∂P.toMeasure) +
      (∑ i ∈ I, ∫ ω, |P.toMeasure[(fun ω => (X i ω : ℝ)-p i) | M i] ω| ∂P.toMeasure) := by
  classical
  let μ := P.toMeasure
  let Y (i : S) (ω : Ω) : ℝ := X i ω
  let p (i : S) := ∫ ω, Y i ω ∂μ
  let rate := ∑ i ∈ I, p i
  let W (ω : Ω) := ∑ i ∈ I, X i ω
  let V (i : S) (ω : Ω) := ∑ j ∈ I \ B i, X j ω
  let U (i : S) (ω : Ω) := ∑ j ∈ B i, X j ω
  let g := poissonVoidStein rate
  have hY (j : S) : Measurable (Y j) := (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp (hX j)
  have hY₀ (j : S) (ω) : 0 ≤ Y j ω := Nat.cast_nonneg _
  have hY₁ (j : S) (ω) : Y j ω ≤ 1 := by dsimp [Y]; exact_mod_cast h01 j ω
  have hYi (j : S) : Integrable (Y j) μ :=
    integrable_boundedReal P (hY j) fun ω => by rw [abs_of_nonneg (hY₀ j ω)]; exact hY₁ j ω
  have hp (j : S) : 0 ≤ p j := integral_nonneg (hY₀ j)
  have hrate : 0 ≤ rate := Finset.sum_nonneg fun i _ => hp i
  have hgm : Measurable g := Measurable.of_discrete
  have hg₀ (k : ℕ) : 0 ≤ g k := (poissonVoidStein_bounds hrate k).1
  have hg₁ (k : ℕ) : g k ≤ 1 := (poissonVoidStein_bounds hrate k).2
  have hgi (f : Ω → ℕ) (hf : Measurable f) : Integrable (g ∘ f) μ :=
    integrable_boundedReal P (hgm.comp hf) fun ω => by
      rw [Function.comp_apply, abs_of_nonneg (hg₀ _)]; exact hg₁ _
  have hW : Measurable W := Finset.measurable_sum I fun i _ => hX i
  have hW' : Measurable (fun ω => W ω-1) := (Measurable.of_discrete (f := fun k : ℕ => k-1)).comp hW
  have hV (i : S) : Measurable (V i) := Finset.measurable_sum _ fun j _ => hX j
  have hWdecomp (i : S) (hi : i ∈ I) (ω : Ω) : W ω = V i ω + U i ω :=
    (Finset.sum_sdiff (hsub i hi)).symm
  let R (i : S) (ω : Ω) := p i*g (W ω) - Y i ω*g (W ω-1)
  let A (i : S) (ω : Ω) := p i*(g (W ω)-g (V i ω))
  let C (i : S) (ω : Ω) := Y i ω*(g (V i ω)-g (W ω-1))
  let T (i : S) (ω : Ω) := g (V i ω)*(p i-Y i ω)
  have hiA (i) : Integrable (A i) μ :=
    ((hgi W hW).sub (hgi (V i) (hV i))).const_mul _
  have hiYg (i : S) (f : Ω → ℕ) (hf : Measurable f) :
      Integrable (fun ω => Y i ω*g (f ω)) μ :=
    (hgi f hf).bdd_mul (hY i).aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hY₀ i ω)] using hY₁ i ω)
  have hiC (i) : Integrable (C i) μ := by
    simp only [C, mul_sub]
    change Integrable ((fun ω => Y i ω * g (V i ω)) - fun ω => Y i ω*g (W ω-1)) μ
    exact (hiYg i (V i) (hV i)).sub (hiYg i _ hW')
  have hiT (i) : Integrable (T i) μ := by
    simp only [T, mul_sub, mul_comm _ (p i), mul_comm (g _) (Y i _)]
    exact ((hgi (V i) (hV i)).const_mul _).sub (hiYg i _ (hV i))
  have hiR (i) : Integrable (R i) μ :=
    ((hgi W hW).const_mul _).sub (hiYg i _ hW')
  have hA (i) (hi : i ∈ I) : |∫ ω, A i ω ∂μ| ≤ ∑ j ∈ B i, p i*p j := by
    have hI : (∫ ω, p i*(U i ω : ℝ) ∂μ) = ∑ j ∈ B i, p i*p j := by
      dsimp only [U]
      push_cast
      simp_rw [Finset.mul_sum]
      change (∫ ω, ∑ j ∈ B i, p i*Y j ω ∂μ) = _
      rw [integral_finsetSum _ (fun j _ => (hYi j).const_mul _)]
      simp_rw [integral_const_mul]
      rfl
    rw [← hI]
    apply abs_integral_le_integral_of_bound P (hiA i)
    · simpa only [U, Nat.cast_sum] using (integrable_finsetSum (B i) (fun j _ => hYi j)).const_mul (p i)
    · exact Eventually.of_forall fun ω => by
        change |p i*(g (W ω)-g (V i ω))| ≤ p i*(U i ω : ℝ)
        rw [abs_mul, abs_of_nonneg (hp i), hWdecomp i hi ω]
        exact mul_le_mul_of_nonneg_left (poissonVoidStein_add_error hrate _ _) (hp i)
  have hC (i) (hi : i ∈ I) : |∫ ω, C i ω ∂μ| ≤
      ∑ j ∈ (B i).erase i, ∫ ω, Y i ω*Y j ω ∂μ := by
    let Q (ω : Ω) := ∑ j ∈ (B i).erase i, X j ω
    have hprod (j : S) : Integrable (fun ω => Y i ω*Y j ω) μ :=
      (hYi j).bdd_mul (hY i).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hY₀ i ω)] using hY₁ i ω)
    have hI : (∫ ω, Y i ω*(Q ω : ℝ) ∂μ) =
        ∑ j ∈ (B i).erase i, ∫ ω, Y i ω*Y j ω ∂μ := by
      simp only [Q, Nat.cast_sum, Finset.mul_sum]
      exact integral_finsetSum _ fun j _ => hprod j
    rw [← hI]
    apply abs_integral_le_integral_of_bound P (hiC i)
    · simpa only [Q,Nat.cast_sum,Finset.mul_sum] using
        (integrable_finsetSum _ fun j _ => hprod j)
    · exact Eventually.of_forall fun ω => by
        change |Y i ω*(g (V i ω)-g (W ω-1))| ≤ Y i ω*(Q ω : ℝ)
        by_cases hz : X i ω = 0
        · simp [Y,hz]
        have ho : X i ω = 1 := by have hh := h01 i ω; omega
        have hU : U i ω = Q ω+1 := by
          dsimp only [U,Q]
          rw [← Finset.sum_erase_add _ _ (hself i hi), ho]
        have hW₁ : W ω-1 = V i ω+Q ω := by rw [hWdecomp i hi ω,hU]; omega
        rw [hW₁,abs_mul,abs_of_nonneg (hY₀ i ω),abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (poissonVoidStein_add_error hrate _ _) (hY₀ i ω)
  have hT (i) (hi : i ∈ I) : |∫ ω, T i ω ∂μ| ≤
      ∫ ω, |μ[(fun ω => Y i ω-p i) | M i] ω| ∂μ := by
    have hm : @Measurable Ω ℝ (M i) inferInstance (g ∘ V i) := hgm.comp (hfar i hi)
    have hh := stein_conditional_term P (hM i hi) hm
      (fun ω => by rw [Function.comp_apply, abs_of_nonneg (hg₀ _)]; exact hg₁ _)
      ((hYi i).sub (integrable_const (p i)))
    have he : (fun ω => T i ω) = fun ω => -(g (V i ω)*(Y i ω-p i)) := by
      funext ω
      dsimp [T]
      ring
    rw [he,integral_neg,abs_neg]
    exact hh
  have hsite (i) (hi : i ∈ I) : |∫ ω, R i ω ∂μ| ≤
      (∑ j ∈ B i, p i*p j) +
      (∑ j ∈ (B i).erase i, ∫ ω, Y i ω*Y j ω ∂μ) +
      (∫ ω, |μ[(fun ω => Y i ω-p i) | M i] ω| ∂μ) := by
    have he (ω : Ω) : R i ω = A i ω+C i ω+T i ω := by
      dsimp only [R,A,C,T]
      ring
    simp_rw [he]
    change |∫ ω, (A i + C i) ω + T i ω ∂μ| ≤ _
    rw [integral_add ((hiA i).add (hiC i)) (hiT i)]
    simp only [Pi.add_apply]
    rw [integral_add (hiA i) (hiC i)]
    exact ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)).trans (add_le_add (add_le_add (hA i hi) (hC i hi)) (hT i hi))
  have he (ω : Ω) :
      ∑ i ∈ I, R i ω = {ω | W ω = 0}.indicator (fun _ => (1 : ℝ)) ω - Real.exp (-rate) := by
    simp only [R,Finset.sum_sub_distrib,← Finset.sum_mul,← Nat.cast_sum,Y]
    rw [poissonVoidStein_equation]
    simp [rate,W,indicator_apply]
  have heI : (∑ i ∈ I, ∫ ω, R i ω ∂μ) =
      prob P {ω | W ω = 0} - Real.exp (-rate) := by
    rw [← integral_finsetSum _ (fun i _ => hiR i)]
    simp_rw [he]
    have hZ : MeasurableSet {ω | W ω = 0} := hW (measurableSet_singleton 0)
    rw [integral_sub ((integrable_const _).indicator hZ) (integrable_const _),
      integral_indicator_const (1 : ℝ) hZ]
    simp [μ,prob]
  change |prob P {ω | W ω = 0} - Real.exp (-rate)| ≤ _
  rw [← heI]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum hsite

/-- The Stein–Chen void bound in terms of events and their intersection
probabilities. A single void event can encode all bins being empty. -/
theorem steinChen_event_void_bound {Ω S : Type} [MeasurableSpace Ω] [DecidableEq S]
    (P : ProbabilityMeasure Ω) (I : Finset S) (B : S → Finset S) (E : S → Set Ω)
    (hE : ∀ i, MeasurableSet (E i))
    (hsub : ∀ i ∈ I, B i ⊆ I) (hself : ∀ i ∈ I, i ∈ B i)
    (M : S → MeasurableSpace Ω) (hM : ∀ i ∈ I, M i ≤ inferInstanceAs (MeasurableSpace Ω))
    (hfar : ∀ i ∈ I, ∀ j ∈ I \ B i, @MeasurableSet Ω (M i) (E j)) :
    |prob P {ω | ∀ i ∈ I, ω ∉ E i} - Real.exp (-∑ i ∈ I, prob P (E i))| ≤
      (∑ i ∈ I, ∑ j ∈ B i, prob P (E i)*prob P (E j)) +
      (∑ i ∈ I, ∑ j ∈ (B i).erase i, prob P (E i ∩ E j)) +
      (∑ i ∈ I, ∫ ω, |P.toMeasure[(fun ω => (E i).indicator (fun _ => (1 : ℝ)) ω -
        prob P (E i)) | M i] ω| ∂P.toMeasure) := by
  classical
  let X (i : S) := (E i).indicator (fun _ : Ω => (1 : ℕ))
  have hX (i) : Measurable (X i) := measurable_const.indicator (hE i)
  have h01 (i ω) : X i ω ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) ω
  have hf (i) (hi : i ∈ I) : @Measurable Ω ℕ (M i) inferInstance
      (fun ω => ∑ j ∈ I \ B i, X j ω) := by
    apply Finset.measurable_sum _
    intro j hj
    exact measurable_const.indicator (hfar i hi j hj)
  have hv := steinChen_void_bound P I B X hX h01 hsub hself M hM hf
  have hcast (i ω) : (X i ω : ℝ) = (E i).indicator (fun _ => (1 : ℝ)) ω := by
    by_cases hw : ω ∈ E i <;> simp [X, hw]
  have hprod (i j : S) (ω : Ω) :
      (E i).indicator (fun _ => (1 : ℝ)) ω * (E j).indicator (fun _ => (1 : ℝ)) ω =
        (E i ∩ E j).indicator (fun _ => (1 : ℝ)) ω := by
    by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [hi, hj]
  have hi (A : Set Ω) (hA : MeasurableSet A) :
      (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P.toMeasure) = prob P A := by
    rw [integral_indicator_const (1 : ℝ) hA]
    simp [prob]
  have he : {ω | (∑ i ∈ I, X i ω) = 0} = {ω | ∀ i ∈ I, ω ∉ E i} := by
    ext ω
    change (∑ i ∈ I, X i ω) = 0 ↔ _
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)]
    simp [X, indicator_apply]
  simp_rw [hcast, hprod, hi _ (hE _), hi _ ((hE _).inter (hE _)), he] at hv
  exact hv

/-- All three vanishing Stein–Chen errors and convergence of the mean
give convergence of the joint void probability. -/
theorem steinChen_event_void_limit {Ω : Type} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {S : ℕ+ → Type} [∀ n, DecidableEq (S n)]
    (I : (n : ℕ+) → Finset (S n)) (B : (n : ℕ+) → S n → Finset (S n))
    (E : (n : ℕ+) → S n → Set Ω) (M : (n : ℕ+) → S n → MeasurableSpace Ω)
    (hE : ∀ n i, MeasurableSet (E n i))
    (hsub : ∀ n i, i ∈ I n → B n i ⊆ I n) (hself : ∀ n i, i ∈ I n → i ∈ B n i)
    (hM : ∀ n i, i ∈ I n → M n i ≤ inferInstanceAs (MeasurableSpace Ω))
    (hfar : ∀ n i, i ∈ I n → ∀ j ∈ I n \ B n i, @MeasurableSet Ω (M n i) (E n j))
    {rate : ℝ} (hrate : Tendsto (fun n => ∑ i ∈ I n, prob P (E n i)) atTop (𝓝 rate))
    (hb₁ : Tendsto (fun n => ∑ i ∈ I n, ∑ j ∈ B n i, prob P (E n i)*prob P (E n j))
      atTop (𝓝 0))
    (hb₂ : Tendsto (fun n => ∑ i ∈ I n, ∑ j ∈ (B n i).erase i, prob P (E n i ∩ E n j))
      atTop (𝓝 0))
    (hb₃ : Tendsto (fun n => ∑ i ∈ I n, ∫ ω,
      |P.toMeasure[(fun ω => (E n i).indicator (fun _ => (1 : ℝ)) ω -
        prob P (E n i)) | M n i] ω| ∂P.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => prob P {ω | ∀ i ∈ I n, ω ∉ E n i}) atTop (𝓝 (Real.exp (-rate))) := by
  have h := (hb₁.add hb₂).add hb₃
  simp only [add_zero] at h
  have hdist : Tendsto (fun n =>
      dist (prob P {ω | ∀ i ∈ I n, ω ∉ E n i}) (Real.exp (-∑ i ∈ I n, prob P (E n i))))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · exact fun _ => dist_nonneg
    · intro n
      simpa only [Real.dist_eq] using
        steinChen_event_void_bound P (I n) (B n) (E n) (hE n)
        (hsub n) (hself n) (M n) (hM n) (hfar n)
  exact (Real.continuous_exp.continuousAt.tendsto.comp hrate.neg).congr_dist (by simpa only [Function.comp_apply, dist_comm] using hdist)

/-- The lattice void limit once the mean and the conditional dependence
term have been identified. The local contribution is supplied by the
proved lattice estimates for b₁ and b₂. -/
theorem lattice_steinChen_void_limit {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (z ε : ℝ) (hε : 0 < ε)
    (I : (n : ℕ+) → Finset (Torus d n))
    (H : (n : ℕ+) → Torus d n → Set ℝ) (hH : ∀ n x, MeasurableSet (H n x))
    (hcut : ∀ n x, H n x ⊆ Ioi (threshold d n z))
    {rate : ℝ}
    (hrate : Tendsto (fun n => ∑ x ∈ I n, prob P {ω | ω (liftSite x) ∈ H n x})
      atTop (𝓝 rate))
    (hb₃ : Tendsto (fun n => ∑ x ∈ I n,
      let r := Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)
      let D := latticeDistantSites (I n) x r
      let Y (ω : Lattice d → ℝ) (y : D) := ω y
      let E := {ω : Lattice d → ℝ | ω (liftSite x) ∈ H n x}
      ∫ ω, |P.toMeasure[(fun ω => E.indicator (fun _ => (1 : ℝ)) ω - prob P E) |
        MeasurableSpace.comap Y inferInstance] ω| ∂P.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => prob P {ω | ∀ x ∈ I n, ω (liftSite x) ∉ H n x}) atTop (𝓝 (Real.exp (-rate))) := by
  classical
  let r (n : ℕ+) := Real.log (((n : ℕ) : ℝ)^d)^(2+2*ε)
  let B (n : ℕ+) (x : Torus d n) := latticeDependenceNeighbors (I n) x (r n)
  let E (n : ℕ+) (x : Torus d n) := {ω : Lattice d → ℝ | ω (liftSite x) ∈ H n x}
  let D (n : ℕ+) (x : Torus d n) := latticeDistantSites (I n) x (r n)
  let Y (n : ℕ+) (x : Torus d n) (ω : Lattice d → ℝ) (y : D n x) := ω y
  let M (n : ℕ+) (x : Torus d n) := MeasurableSpace.comap (Y n x) inferInstance
  have hE (n : ℕ+) (x : Torus d n) : MeasurableSet (E n x) :=
    (measurable_pi_apply (liftSite x)) (hH n x)
  have hsub (n : ℕ+) (x : Torus d n) (_ : x ∈ I n) : B n x ⊆ I n := Finset.filter_subset _ _
  have hself (n : ℕ+) (x : Torus d n) (hx : x ∈ I n) : x ∈ B n x := by
    have hr : 0 ≤ r n := Real.rpow_nonneg (Real.log_nonneg (one_le_pow₀
      (by exact_mod_cast n.pos))) _
    exact Finset.mem_filter.mpr ⟨hx, fun _ => by simpa only [sub_self, abs_zero] using hr⟩
  have hM (n : ℕ+) (x : Torus d n) (_ : x ∈ I n) : M n x ≤ inferInstanceAs (MeasurableSpace (Lattice d → ℝ)) :=
    (Measurable.of_eval fun _ => measurable_pi_apply _).comap_le
  have hfar (n : ℕ+) (x : Torus d n) (_ : x ∈ I n) (y : Torus d n) (hy : y ∈ I n \ B n x) :
      @MeasurableSet _ (M n x) (E n y) := by
    let j : D n x := ⟨liftSite y, Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
    exact ⟨(fun v : D n x → ℝ => v j) ⁻¹' H n y, measurable_pi_apply j (hH n y), rfl⟩
  have hcut' (n : ℕ+) (x : Torus d n) : E n x ⊆ {ω | threshold d n z < ω (liftSite x)} :=
    fun _ h => hcut n x h
  exact steinChen_event_void_limit I B E M hE hsub hself hM hfar hrate
    (lattice_steinChen_b1_tendsto_zero hd hP z ε hε I E hcut')
    (lattice_steinChen_b2_tendsto_zero hd hP z ε hε I E hcut') hb₃

end ZeroAverageGFF
