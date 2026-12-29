module
public import ZeroAverageGFF.SpatialMarkov

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset

namespace ZeroAverageGFF

private theorem gaussian_upper_tail {A : Type} [MeasurableSpace A]
    {P : ProbabilityMeasure A} {X : A → ℝ}
    (hX : HasGaussianLaw X P.toMeasure) (hc : (∫ a, X a ∂P.toMeasure) = 0)
    {v u : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (hb : Var[X; P.toMeasure] ≤ v) :
    prob P {a | u ≤ X a} ≤ Real.exp (-u^2 / (2*v)) := by
  let t := u / v
  have ht : 0 ≤ t := div_nonneg hu hv.le
  have hm : mgf X P.toMeasure t = Real.exp (Var[X; P.toMeasure] * t^2 / 2) := by
    rw [← mgf_id_map hX.aemeasurable, hX.map_eq_gaussianReal, mgf_id_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg _ _), hc]
    ring_nf
  have hp := (Real.exp_pos _).trans_eq hm.symm
  calc
    _ ≤ Real.exp (-t*u) * mgf X P.toMeasure t :=
      measure_ge_le_exp_mul_mgf u ht (mgf_pos_iff.mp hp)
    _ ≤ Real.exp (-t*u + v*t^2/2) := by
      rw [hm, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg t)])
    _ = _ := by congr 1; dsimp [t]; field_simp; ring

theorem gaussian_abs_tail {A : Type} [MeasurableSpace A]
    {P : ProbabilityMeasure A} {X : A → ℝ}
    (hX : HasGaussianLaw X P.toMeasure) (hc : (∫ a, X a ∂P.toMeasure) = 0)
    {v u : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (hb : Var[X; P.toMeasure] ≤ v) :
    prob P {a | u ≤ |X a|} ≤ 2 * Real.exp (-u^2 / (2*v)) := by
  have he : {a | u ≤ |X a|} = {a | u ≤ X a} ∪ {a | u ≤ -X a} := by
    ext a
    simp only [mem_ofPred_eq, mem_union, abs_eq_max_neg, le_max_iff]
  rw [he]
  have hn : HasGaussianLaw (fun a => -X a) P.toMeasure := hX.neg
  have hm : (∫ a, -X a ∂P.toMeasure) = 0 := by rw [integral_neg, hc, neg_zero]
  have hvar : Var[fun a => -X a; P.toMeasure] ≤ v := by
    simpa only [variance_fun_neg] using hb
  exact (measureReal_union_le _ _).trans (by
    rw [two_mul]
    exact add_le_add (gaussian_upper_tail hX hc hv hu hb) (gaussian_upper_tail hn hm hv hu hvar))

private theorem prob_preimage {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : ProbabilityMeasure A) {f : A → B} (hf : Measurable f)
    {s : Set B} (hs : MeasurableSet s) :
    prob P (f ⁻¹' s) = prob (P.map f) s := by
  unfold prob Measure.real
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hs]

variable {d : ℕ} {n : ℕ+}

theorem interior_mem_innerBox {x : Torus d n} (hx : interior x) :
    x ∈ torusInnerBox d n := by
  intro i
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hr : (1 : ℝ) ≤ ((n : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow hn (by norm_num)
  have hi := hx i
  change ((n : ℕ) : ℝ) ^ (3 / 4 : ℝ) < ((x i).val : ℝ) ∧
    ((x i).val : ℝ) ≤ (n : ℕ) - ((n : ℕ) : ℝ) ^ (3 / 4 : ℝ) at hi
  change 1 ≤ ((x i).val : ℤ) ∧ ((x i).val : ℤ) ≤ ((n : ℕ) : ℤ) - 2
  have hleft : 1 < (x i).val := by exact_mod_cast hr.trans_lt hi.1
  refine ⟨by omega, ?_⟩
  have hxlt := ZMod.val_lt (x i)
  have hn' : (1 : ℝ) < (n : ℕ) := by exact_mod_cast (show 1 < (n : ℕ) by omega)
  have hr' := Real.one_lt_rpow hn' (show (0 : ℝ) < 3 / 4 by norm_num)
  have h : (x i).val + 1 < (n : ℕ) := by exact_mod_cast
    (show ((x i).val : ℝ) + 1 < (n : ℕ) by linarith only [hi.2, hr'])
  omega

/-- Given a common variance bound for the first-exit averages, the residual
coupling satisfies the Gaussian union bound of Abächerli's Theorem 2.3. -/
theorem innerBox_coupling_tail {P : ProbabilityMeasure (Torus d n → ℝ)}
    {L : ProbabilityMeasure (Lattice d → ℝ)} {J : ProbabilityMeasure (PairFields d n)}
    (hP : IsGFF torusGreen P) (hL : IsGFF latticeGreen L)
    (hJT : J.map Prod.fst = P) (hJZ : J.map Prod.snd = L)
    (BT : Finset (Torus d n)) (BZ : Finset (Lattice d)) {v ε : ℝ}
    (hv : 0 < v) (hε : 0 < ε)
    (hJ : ∀ᵐ ω ∂J.toMeasure, ∀ x ∈ torusInnerBox d n,
      ω.1 x - ω.2 (liftSite x) =
        (∑ z ∈ BT, exitWeight (torusInnerBox d n) x z * ω.1 z) -
        (∑ z ∈ BZ, exitWeight (latticeInnerBox d n) (liftSite x) z * ω.2 z))
    (hT : ∀ x : Torus d n, interior x →
      (∑ z ∈ BT, ∑ y ∈ BT, exitWeight (torusInnerBox d n) x z *
        exitWeight (torusInnerBox d n) x y * torusGreen z y) ≤ v)
    (hZ : ∀ x : Torus d n, interior x →
      (∑ z ∈ BZ, ∑ y ∈ BZ, exitWeight (latticeInnerBox d n) (liftSite x) z *
        exitWeight (latticeInnerBox d n) (liftSite x) y * latticeGreen z y) ≤ v) :
    prob J {ω | ∃ x, interior x ∧ ε ≤ |ω.1 x - ω.2 (liftSite x)|} ≤
      4 * ((n : ℕ) : ℝ)^d * Real.exp (-ε^2 / (8*v)) := by
  classical
  let I := Finset.univ.filter (interior (n := n) (d := d))
  let F (x : Torus d n) (ω : Torus d n → ℝ) :=
    ∑ z ∈ BT, exitWeight (torusInnerBox d n) x z * ω z
  let H (x : Torus d n) (ω : Lattice d → ℝ) :=
    ∑ z ∈ BZ, exitWeight (latticeInnerBox d n) (liftSite x) z * ω z
  let S (x : Torus d n) := {ω : Torus d n → ℝ | ε/2 ≤ |F x ω|}
  let T (x : Torus d n) := {ω : Lattice d → ℝ | ε/2 ≤ |H x ω|}
  let E (x : Torus d n) : Set (PairFields d n) :=
    (Prod.fst ⁻¹' S x) ∪ (Prod.snd ⁻¹' T x)
  have hexp : -(ε/2)^2 / (2*v) = -ε^2 / (8*v) := by ring
  have site (x : Torus d n) (hx : x ∈ I) :
      prob J (E x) ≤ 4 * Real.exp (-ε^2 / (8*v)) := by
    have hx' := (Finset.mem_filter.mp hx).2
    have hFm : Measurable (F x) := Finset.measurable_sum BT fun z _ =>
      measurable_const.mul (measurable_pi_apply z)
    have hHm : Measurable (H x) := Finset.measurable_sum BZ fun z _ =>
      measurable_const.mul (measurable_pi_apply z)
    have hs : MeasurableSet (S x) := measurableSet_le measurable_const (continuous_abs.measurable.comp hFm)
    have ht : MeasurableSet (T x) := measurableSet_le measurable_const (continuous_abs.measurable.comp hHm)
    obtain ⟨hf, hfc, hfv⟩ := boundaryAverage_gaussian_variance hP BT
      (exitWeight (torusInnerBox d n) x)
    obtain ⟨hh, hhc, hhv⟩ := boundaryAverage_gaussian_variance hL BZ
      (exitWeight (latticeInnerBox d n) (liftSite x))
    have hf' := gaussian_abs_tail hf hfc hv (show 0 ≤ ε/2 by positivity)
      (hfv.trans_le (hT x hx'))
    have hh' := gaussian_abs_tail hh hhc hv (show 0 ≤ ε/2 by positivity)
      (hhv.trans_le (hZ x hx'))
    have he : prob J (E x) ≤ prob J (Prod.fst ⁻¹' S x) + prob J (Prod.snd ⁻¹' T x) :=
      measureReal_union_le _ _
    rw [prob_preimage J measurable_fst hs, prob_preimage J measurable_snd ht, hJT, hJZ] at he
    rw [hexp] at hf' hh'
    calc
      _ ≤ prob P (S x) + prob L (T x) := he
      _ ≤ _ := by linarith only [hf', hh']
  have hae : ∀ᵐ ω ∂J.toMeasure, ω ∈ {ω | ∃ x, interior x ∧ ε ≤ |ω.1 x - ω.2 (liftSite x)|} →
      ω ∈ ⋃ x ∈ I, E x := by
    filter_upwards [hJ] with ω hω
    rintro ⟨x, hx, hεx⟩
    apply mem_iUnion₂.mpr
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, hx⟩, ?_⟩
    have h := hω x (interior_mem_innerBox hx)
    change _ = F x ω.1 - H x ω.2 at h
    rw [h] at hεx
    have ha := hεx.trans (abs_sub (F x ω.1) (H x ω.2))
    change ε/2 ≤ |F x ω.1| ∨ ε/2 ≤ |H x ω.2|
    by_contra! hn
    linarith only [ha, hn.1, hn.2]
  have hc : (I.card : ℝ) ≤ ((n : ℕ) : ℝ)^d := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Torus d n))) (p := interior)
    exact_mod_cast (show I.card ≤ (n : ℕ)^d by
      simpa [Torus, Fintype.card_fun] using h)
  calc
    _ ≤ prob J (⋃ x ∈ I, E x) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
    _ ≤ ∑ x ∈ I, prob J (E x) := measureReal_biUnion_finset_le I E
    _ ≤ ∑ _x ∈ I, 4 * Real.exp (-ε^2 / (8*v)) := Finset.sum_le_sum site
    _ = (I.card : ℝ) * (4 * Real.exp (-ε^2 / (8*v))) := by simp
    _ ≤ ((n : ℕ) : ℝ)^d * (4 * Real.exp (-ε^2 / (8*v))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- Polynomial bounds for the two boundary variance sums suffice for the
unchanged statement of Lemma 2.8. -/
theorem lemma_2_8_of_boundary_variance
    (h : ∀ d : ℕ, 3 ≤ d → ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧
      ∀ (n : ℕ+) (x : Torus d n), interior x →
        ∀ (BT : Finset (Torus d n)) (BZ : Finset (Lattice d)),
          (BT : Set (Torus d n)) = exteriorBoundary (torusInnerBox d n) →
          (BZ : Set (Lattice d)) = exteriorBoundary (latticeInnerBox d n) →
          (∑ z ∈ BT, ∑ y ∈ BT, exitWeight (torusInnerBox d n) x z *
            exitWeight (torusInnerBox d n) x y * torusGreen z y) ≤
            A / ((n : ℕ) : ℝ)^γ ∧
          (∑ z ∈ BZ, ∑ y ∈ BZ, exitWeight (latticeInnerBox d n) (liftSite x) z *
            exitWeight (latticeInnerBox d n) (liftSite x) y * latticeGreen z y) ≤
            A / ((n : ℕ) : ℝ)^γ) :
    Lemma28 := by
  intro d hd P L hP hL
  obtain ⟨A, γ, hA, hγ, hb⟩ := h d hd
  have all n := exists_innerBox_residual_coupling hd (hP n) hL
  choose BT BZ Q hBT hBZ hQT hQZ hQ using all
  refine ⟨Q, fun n => ⟨hQT n, hQZ n⟩, 1/(8*A), γ, by positivity, hγ, ?_⟩
  intro n ε hε
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hr : 0 < ((n : ℕ) : ℝ)^γ := Real.rpow_pos_of_pos hn _
  have he : -ε^2 / (8*(A / ((n : ℕ) : ℝ)^γ)) =
      -(1/(8*A)) * ε^2 * ((n : ℕ) : ℝ)^γ := by
    field_simp
  rw [← he]
  exact innerBox_coupling_tail (hP n) hL (hQT n) (hQZ n) (BT n) (BZ n)
    (div_pos hA hr) hε (hQ n)
    (fun x hx => (hb n x hx _ _ (hBT n) (hBZ n)).1)
    (fun x hx => (hb n x hx _ _ (hBT n) (hBZ n)).2)

/-- The near-pair count and the far Green bound control the boundary
variance sum, as in Abächerli's (2.8)–(2.11). -/
theorem boundary_variance_near_far {S : Type} (B : Finset S) (w : S → ℝ)
    (G : S → S → ℝ) (near : S × S → Prop) [DecidablePred near]
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : ∀ z ∈ B, 0 ≤ w z ∧ w z ≤ a)
    (hm : ∑ z ∈ B, w z ≤ 1)
    (hnear : ∀ p ∈ B ×ˢ B, near p → G p.1 p.2 ≤ b)
    (hfar : ∀ p ∈ B ×ˢ B, ¬ near p → G p.1 p.2 ≤ c) :
    (∑ z ∈ B, ∑ y ∈ B, w z * w y * G z y) ≤
      (((B ×ˢ B).filter near).card : ℝ) * (a^2*b) + c := by
  let D := B ×ˢ B
  let Z (p : S × S) := w p.1 * w p.2 * G p.1 p.2
  let W (p : S × S) := w p.1 * w p.2
  have hW (p : S × S) (hp : p ∈ D) : 0 ≤ W p ∧ W p ≤ a^2 := by
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    exact ⟨mul_nonneg (hw _ hp₁).1 (hw _ hp₂).1,
      (mul_le_mul (hw _ hp₁).2 (hw _ hp₂).2 (hw _ hp₂).1 ha).trans_eq (by ring)⟩
  have hsum : ∑ p ∈ D, W p ≤ 1 := by
    rw [show (∑ p ∈ D, W p) = (∑ z ∈ B, w z)^2 by
      simp only [D, W, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]]
    have h0 : 0 ≤ ∑ z ∈ B, w z := Finset.sum_nonneg fun z hz => (hw z hz).1
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1 + ∑ z ∈ B, w z by linarith)]
  have hn : ∑ p ∈ D.filter near, Z p ≤ (D.filter near).card * (a^2*b) :=
    (Finset.sum_le_sum fun p hp => by
      obtain ⟨hpD, hpn⟩ := Finset.mem_filter.mp hp
      exact (mul_le_mul_of_nonneg_left (hnear p hpD hpn) (hW p hpD).1).trans
        (mul_le_mul_of_nonneg_right (hW p hpD).2 hb)).trans_eq (by simp)
  have hf : ∑ p ∈ D.filter (fun p => ¬ near p), Z p ≤ c := by
    calc
      _ ≤ ∑ p ∈ D.filter (fun p => ¬ near p), W p * c := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpD, hpf⟩ := Finset.mem_filter.mp hp
        exact mul_le_mul_of_nonneg_left (hfar p hpD hpf) (hW p hpD).1
      _ ≤ c := by
        rw [← Finset.sum_mul]
        conv_rhs => rw [← one_mul c]
        apply mul_le_mul_of_nonneg_right _ hc
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p hp _ => (hW p hp).1)).trans hsum
  rw [show (∑ z ∈ B, ∑ y ∈ B, w z * w y * G z y) = ∑ p ∈ D, Z p by
    rw [Finset.sum_product]]
  rw [← Finset.sum_filter_add_sum_filter_not D near Z]
  exact add_le_add hn hf

end ZeroAverageGFF
