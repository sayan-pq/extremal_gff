module
public import ZeroAverageGFF.Boundary
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Interval
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal CompactlySupported
namespace ZeroAverageGFF
variable {d : ℕ} {n : ℕ+}

/-! # Equations (6)–(14)

Majorize the number of high lattice marks by integration against one fixed
continuous cutoff. Weak convergence then gives tightness on the real line.
-/

theorem prob_pullback {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (Q : ProbabilityMeasure Ω) {f : Ω → S} (hf : Measurable f) {A : Set S}
    (hA : MeasurableSet A) : prob Q (f ⁻¹' A) = prob (Q.map f) A := by
  rw [prob, prob, measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hf hA]

theorem box_cutoff (d : ℕ) (a b : ℝ) (hab : a < b) :
    ∃ f : Test d, (∀ p, 0 ≤ f p) ∧
      (∀ (u : Cube d) (z : ℝ), b ≤ z → f (u, z) = 1) := by
  let K (r : ℝ) := (univ : Set (Cube d)) ×ˢ Ici (r : WithTop ℝ)
  have compact (r : ℝ) : IsCompact (K r) := by
    unfold K
    rw [← Icc_top]
    exact isCompact_univ.prod isCompact_Icc
  let U := (univ : Set (Cube d)) ×ˢ Ioi (a : WithTop ℝ)
  have hu : IsClosed Uᶜ := (isOpen_univ.prod isOpen_Ioi).isClosed_compl
  have hd : Disjoint Uᶜ (K b) :=
    disjoint_left.mpr fun x hx hx' => hx ⟨mem_univ _, (WithTop.coe_lt_coe.mpr hab).trans_le hx'.2⟩
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hu (compact b).isClosed hd
  have hs : Function.support f ⊆ U := fun x hx => by_contra fun hn => hx (hf0 hn)
  have hcf : HasCompactSupport ⇑f :=
    HasCompactSupport.of_support_subset_isCompact (compact a)
      (fun x hx => ⟨mem_univ _, mem_Ici.mpr (mem_Ioi.mp (hs hx).2).le⟩)
  exact ⟨⟨f, hcf⟩, fun p => (hf p).1,
    fun u z hz => hf1 (show (u, (z : WithTop ℝ)) ∈ K b from
      ⟨mem_univ _, WithTop.coe_le_coe.mpr hz⟩)⟩

theorem weak_upper_tight {P : ℕ+ → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}
    (ht : Tendsto P atTop (𝓝 η)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, prob (P n) (Ici M) < ε := by
  have htail := tendsto_measure_iInter_atTop (μ := η.toMeasure)
    (s := fun z : ℝ => Ici z) (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ h => Ici_subset_Ici.mpr h) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ z : ℝ, Ici z) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ici, notMem_empty, iff_false]
    exact fun h => (lt_add_one x).not_ge (h (x+1))
  rw [he, measure_empty] at htail
  obtain ⟨M, hM, h⟩ := ((eventually_gt_atTop 0).and
    (htail.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))).exists
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht
    (isClosed_Ici (a := M))
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt h)] with n hn
  exact ENNReal.toReal_lt_of_lt_ofReal hn

theorem tight_zeta {L : LatticeLaw d} {P : TorusLaws d} {Q : JointLaws d}
    (hQ : IsCoupling P L Q) (hlim : ∃ η, BoxLimit L η)
    (f : Test d) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      prob (Q n) {ω | M ≤ (zeta n ω.2).eval f} < ε := by
  obtain ⟨η, _, ht⟩ := hlim
  have hc := PointMeasure.continuous_eval f
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hc
  obtain ⟨M, hM, h⟩ := weak_upper_tight hmap hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [h] with n hn
  have h₁ := hc.measurable (measurableSet_Ici (a := M))
  have h₂ := (continuous_zeta (n := n)).measurable h₁
  rw [← prob_pullback _ hc.measurable measurableSet_Ici,
      ← prob_pullback _ continuous_zeta.measurable h₁,
      ← (hQ n).2, ← prob_pullback _ measurable_snd h₂] at hn
  exact hn


theorem good_comparison {g f : Test d} {δ K γ : ℝ}
    (hg : ∀ (u : Cube d) (z : ℝ), z ≤ δ → g (u, z) = 0)
    (hK : 0 ≤ K) (hlip : ∀ (u : Cube d) (z w : ℝ), |g (u, z) - g (u, w)| ≤ K * |z - w|)
    (hf : ∀ p, 0 ≤ f p) (hone : ∀ (u : Cube d) (z : ℝ), δ - 1 ≤ z → f (u, z) = 1)
    (hγ : 0 < γ) (hγ' : γ < 1) {ω : PairFields d n}
    (ha : ω ∈ eventA d n δ) (hb : ω ∈ eventB d n δ) (hc : ω ∈ eventC d n γ) :
    |(etaTilde ω.1).eval g - (zeta n ω.2).eval g| ≤ K * γ * (zeta n ω.2).eval f := by
  unfold etaTilde zeta
  simp only [PointMeasure.eval_atoms, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  let a := mark d n (ω.1 x)
  let b := mark d n (ω.2 (liftSite x))
  let u := cubePosition x
  change |g (u, a) - g (u, b)| ≤ K * γ * f (u, b)
  have hz (h : a ≤ δ) (h' : b ≤ δ) : |g (u, a) - g (u, b)| ≤ K * γ * f (u, b) := by
    rw [hg _ _ h, hg _ _ h', sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hK hγ.le) (hf _)
  by_cases hi : interior x
  · have hab : |a - b| ≤ γ := hc x hi
    by_cases h : δ - 1 ≤ b
    · rw [hone u b h, mul_one]
      exact (hlip u a b).trans (mul_le_mul_of_nonneg_left hab hK)
    · exact hz (by linarith [(abs_le.mp hab).2]) (by linarith)
  · exact hz (ha x hi) (hb x hi)

theorem prob_four {Ω : Type} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    {S A B C D : Set Ω} (hs : ∀ ω ∈ S, ω ∈ A → ω ∈ B → ω ∈ C → ω ∈ D) :
    prob Q S ≤ prob Q Aᶜ + prob Q Bᶜ + prob Q Cᶜ + prob Q D := by
  have incl : S ⊆ Aᶜ ∪ Bᶜ ∪ Cᶜ ∪ D := by
    intro ω h
    by_cases ha : ω ∈ A
    · by_cases hb : ω ∈ B
      · by_cases hc : ω ∈ C
        · exact Or.inr (hs ω h ha hb hc)
        · exact Or.inl (Or.inr hc)
      · exact Or.inl (Or.inl (Or.inr hb))
    · exact Or.inl (Or.inl (Or.inl ha))
  apply (measureReal_mono incl (measure_ne_top Q.toMeasure _)).trans
  exact (measureReal_union_le _ _).trans
    (add_le_add_left ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _)) _)

theorem testEstimate : TestEstimate := by
  intro d _ P L Q hQ good hlim g ht ε hε
  obtain ⟨_, ⟨δ, hg⟩, ⟨K, hK, hlip⟩⟩ := ht
  obtain ⟨f, hf, hone⟩ := box_cutoff d (δ - 2) (δ - 1) (by linarith)
  apply tendsto_order.mpr
  refine ⟨fun _ hx => Eventually.of_forall fun _ => hx.trans_le measureReal_nonneg, ?_⟩
  intro r hr
  have hr' : 0 < r / 4 := by positivity
  obtain ⟨M, hM, htail⟩ := tight_zeta hQ hlim f hr'
  obtain ⟨γ, hγ, hsmall⟩ := exists_between (lt_min zero_lt_one
    (show 0 < ε / ((K + 1) * M) by positivity))
  obtain ⟨hγ', hsmall⟩ := lt_min_iff.mp hsmall
  have hε' : K * γ * M < ε := by
    rw [lt_div_iff₀ (by positivity)] at hsmall
    linarith only [hsmall, mul_pos hγ hM]
  obtain ⟨hA, hB, hC⟩ := good δ γ hγ hγ'
  filter_upwards [htail, hA.eventually_lt_const hr', hB.eventually_lt_const hr',
    hC.eventually_lt_const hr'] with n hD ha hb hc
  refine (prob_four (Q n) (A := eventA d n δ) (B := eventB d n δ) (C := eventC d n γ)
    (D := {ω | M ≤ (zeta n ω.2).eval f}) ?_).trans_lt (by linarith only [hD, ha, hb, hc])
  intro ω hw h₁ h₂ h₃
  by_contra hn
  have hlt : (zeta n ω.2).eval f < M := lt_of_not_ge hn
  have hle := good_comparison hg hK hlip hf hone hγ hγ' h₁ h₂ h₃
  exact hε'.not_ge (le_trans hw (hle.trans (mul_le_mul_of_nonneg_left hlt.le
    (mul_nonneg hK hγ.le))))

end ZeroAverageGFF
