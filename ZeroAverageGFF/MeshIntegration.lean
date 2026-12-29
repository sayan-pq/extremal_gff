module
public import ZeroAverageGFF.RectangleMesh
public import ZeroAverageGFF.HeightCutoff

/-! # Integrating step approximations on a rectangle mesh -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology CompactlySupported

namespace ZeroAverageGFF

/-- Choose one test value on each nonempty partition cell. -/
theorem exists_partition_weights {X J : Type*} (F : Finset J) (A : J → Set X)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {ε : ℝ}
    (h : ∀ j ∈ F, ∀ x ∈ A j, ∀ y ∈ A j, |f x-f y| ≤ ε) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ j ∈ F, ∀ x ∈ A j, |f x-w j| ≤ ε := by
  classical
  let w (j : J) := if hA : (A j).Nonempty then f hA.choose else 0
  refine ⟨w, fun j => ?_, fun j hj x hx => ?_⟩
  · unfold w
    split_ifs
    · exact hf _
    · exact le_rfl
  · let hA : (A j).Nonempty := ⟨x,hx⟩
    simpa only [w, dite_eq_left hA] using h j hj x hx hA.choose hA.choose_spec

/-- Integration of a step approximation incurs at most its uniform
error times the mass of the union of its partition cells. -/
theorem integral_partition_error {X J : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Finset J) (A : J → Set X) (w : J → ℝ)
    (hm : ∀ j ∈ F, MeasurableSet (A j))
    (hd : (F : Set J).PairwiseDisjoint A)
    (hmass : μ (⋃ j ∈ F, A j) ≠ ⊤)
    {f : X → ℝ} (hf : Integrable f μ) {ε : ℝ}
    (hzero : ∀ x ∉ ⋃ j ∈ F, A j, f x = 0)
    (happrox : ∀ j ∈ F, ∀ x ∈ A j, |f x - w j| ≤ ε) :
    |(∫ x, f x ∂μ) - ∑ j ∈ F, w j * μ.real (A j)| ≤
      ε * μ.real (⋃ j ∈ F, A j) := by
  classical
  let U := ⋃ j ∈ F, A j
  let q (j : J) := (A j).indicator (fun _ : X => w j)
  let g (x : X) := ∑ j ∈ F, q j x
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ hm
  have hq (j) (hj : j ∈ F) : Integrable (q j) μ := by
    apply (integrable_indicator_iff (hm j hj)).mpr
    exact integrableOn_const (ne_top_of_le_ne_top hmass (measure_mono (fun x hx =>
      mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,hx⟩⟩)))
  have hg : Integrable g μ := integrable_finsetSum _ hq
  have hgi : (∫ x, g x ∂μ) = ∑ j ∈ F, w j * μ.real (A j) := by
    rw [integral_finsetSum _ hq]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_indicator_const _ (hm j hj), smul_eq_mul, mul_comm]
  have hbound (x) : |f x - g x| ≤ U.indicator (fun _ => ε) x := by
    by_cases hx : x ∈ U
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
      have hval : g x = w j := by
        unfold g
        rw [Finset.sum_eq_single_of_mem j hj]
        · exact indicator_of_mem hxj _
        · intro i hi hij
          exact indicator_of_notMem
            (fun hxi => Set.disjoint_left.mp (hd hi hj hij) hxi hxj) _
      rw [hval, indicator_of_mem hx]
      exact happrox j hj x hxj
    · rw [hzero x hx, indicator_of_notMem hx]
      have hg0 : g x = 0 := Finset.sum_eq_zero fun j hj =>
        indicator_of_notMem (fun h => hx (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,h⟩⟩)) _
      simp [hg0]
  rw [← hgi, ← integral_sub hf hg]
  calc
    _ ≤ ∫ x, |f x-g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, U.indicator (fun _ => ε) x ∂μ :=
      integral_mono (hf.sub hg).abs ((integrable_indicator_iff hU).mpr (integrableOn_const hmass)) hbound
    _ = _ := by rw [integral_indicator_const _ hU, smul_eq_mul, mul_comm]

theorem test_zero_below_height {d : ℕ} (f : Test d) :
    ∃ z : ℝ, ∀ x : BoxE d, x.2 ≤ (z : WithTop ℝ) → f x = 0 := by
  obtain ⟨v, hv⟩ := f.hasCompactSupport'.bddBelow_image (f := Prod.snd) continuous_snd.continuousOn
  obtain ⟨a, ha⟩ := exists_lt v
  obtain ⟨z, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
  refine ⟨z, fun x hx => ?_⟩
  by_contra hne
  have hs := hv (mem_image_of_mem Prod.snd (subset_tsupport _ hne))
  exact ha.not_ge (hs.trans hx)

/-- The Poisson Laplace expression for a test is approximated by the
same partition weights used on the lattice side. -/
theorem poisson_partition_integral_error {X J : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : Finset J) (A : J → Set X) (w : J → ℝ)
    (hm : ∀ j ∈ F, MeasurableSet (A j))
    (hd : (F : Set J).PairwiseDisjoint A)
    (hmass : μ (⋃ j ∈ F, A j) ≠ ⊤)
    {f : X → ℝ} (hf : Integrable (fun x => 1-Real.exp (-f x)) μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hw : ∀ j ∈ F, 0 ≤ w j) {ε : ℝ}
    (hzero : ∀ x ∉ ⋃ j ∈ F, A j, f x = 0)
    (happrox : ∀ j ∈ F, ∀ x ∈ A j, |f x - w j| ≤ ε) :
    |Real.exp (-(∑ j ∈ F, μ.real (A j)*(1-Real.exp (-w j)))) -
      Real.exp (-(∫ x, (1-Real.exp (-f x)) ∂μ))| ≤
      ε * μ.real (⋃ j ∈ F, A j) := by
  have hsum : 0 ≤ ∑ j ∈ F, μ.real (A j)*(1-Real.exp (-w j)) :=
    Finset.sum_nonneg fun j hj => mul_nonneg measureReal_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw j hj))))
  have hint : 0 ≤ ∫ x, (1-Real.exp (-f x)) ∂μ :=
    integral_nonneg fun x => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ x)))
  apply (abs_exp_neg_sub_exp_neg_le hsum hint).trans
  rw [abs_sub_comm]
  simp_rw [mul_comm (μ.real (A _))]
  refine integral_partition_error μ F A (fun j => 1-Real.exp (-w j)) hm hd hmass hf
    (fun x hx => by simp [hzero x hx]) fun j hj x hx => ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact (abs_exp_neg_sub_exp_neg_le (hf₀ x) (hw j hj)).trans (happrox j hj x hx)

theorem integrable_zeta_measureReal {d : ℕ} {P : LatticeLaw d} (n : ℕ+)
    {A : Set (BoxE d)} (hA : MeasurableSet A) :
    Integrable (fun ω => (zeta n ω).μ.real A) P.toMeasure := by
  have he (ω : Lattice d → ℝ) :
      (zeta n ω).μ.real A = (latticeBoxCount n A ω : ℝ) := by
    rw [Measure.real, ← latticeBoxCount_eq n hA, ENNReal.toReal_natCast]
  simp_rw [he]
  apply (integrable_const (Fintype.card (Torus d n) : ℝ)).mono'
    ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp
      (latticeBoxCount_measurable n hA)).aestronglyMeasurable
  refine Eventually.of_forall fun ω => ?_
  change ‖(latticeBoxCount n A ω : ℝ)‖ ≤ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (Finset.card_le_univ _ : latticeBoxCount n A ω ≤ Fintype.card (Torus d n))

theorem integrable_exp_neg_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) :
    Integrable (fun x => Real.exp (-f x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (Real.continuous_exp.measurable.comp
    hf.neg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h₀ x))

/-- For the lattice process, a uniform cell approximation bounds error
in the expected Laplace test by the expected number of points above the cutoff. -/
theorem lattice_partition_integral_error {d : ℕ} {P : LatticeLaw d} (n : ℕ+)
    {J : Type*} (F : Finset J) (A : J → Set (BoxE d)) (w : J → ℝ)
    (hm : ∀ j ∈ F, MeasurableSet (A j))
    (hd : (F : Set J).PairwiseDisjoint A)
    {f : Test d} (hf : ∀ x, 0 ≤ f x) (hw : ∀ j ∈ F, 0 ≤ w j)
    {ε : ℝ} (hzero : ∀ x ∉ ⋃ j ∈ F, A j, f x = 0)
    (happrox : ∀ j ∈ F, ∀ x ∈ A j, |f x - w j| ≤ ε) :
    |(∫ ω, Real.exp (-(zeta n ω).eval f) ∂P.toMeasure) -
      (∫ ω, Real.exp (-(∑ j ∈ F, w j * (zeta n ω).μ.real (A j))) ∂P.toMeasure)| ≤
      ε * (∫ ω, (zeta n ω).μ.real (⋃ j ∈ F, A j) ∂P.toMeasure) := by
  let U := ⋃ j ∈ F, A j
  let u (ω : Lattice d → ℝ) := (zeta n ω).eval f
  let v (ω : Lattice d → ℝ) := ∑ j ∈ F, w j * (zeta n ω).μ.real (A j)
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ hm
  have hu : Measurable u := ((PointMeasure.continuous_eval f).comp continuous_zeta).measurable
  have hv : Measurable v := by
    unfold v
    apply Finset.measurable_sum
    intro j hj
    have he (ω : Lattice d → ℝ) :
        (zeta n ω).μ.real (A j) = (latticeBoxCount n (A j) ω : ℝ) := by
      rw [Measure.real, ← latticeBoxCount_eq n (hm j hj), ENNReal.toReal_natCast]
    simp_rw [he]
    exact measurable_const.mul ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp
      (latticeBoxCount_measurable n (hm j hj)))
  have hu₀ ω : 0 ≤ u ω := integral_nonneg hf
  have hv₀ ω : 0 ≤ v ω := Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) measureReal_nonneg
  have hui := integrable_exp_neg_of_nonneg (μ := P.toMeasure) hu hu₀
  have hvi := integrable_exp_neg_of_nonneg (μ := P.toMeasure) hv hv₀
  change |(∫ ω, Real.exp (-u ω) ∂P.toMeasure) - (∫ ω, Real.exp (-v ω) ∂P.toMeasure)| ≤ _
  rw [← integral_sub hui hvi, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hui.sub hvi).abs
    ((integrable_zeta_measureReal (P := P) n hU).const_mul ε) fun ω => ?_)
  apply (abs_exp_neg_sub_exp_neg_le (hu₀ ω) (hv₀ ω)).trans
  change |(∫ x, f x ∂(zeta n ω).μ) - ∑ j ∈ F, w j * (zeta n ω).μ.real (A j)| ≤ _
  have : IsFiniteMeasure (zeta n ω).μ := by
    unfold zeta PointMeasure.atoms
    infer_instance
  exact integral_partition_error _ F A w hm hd (measure_ne_top _ _)
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport') hzero happrox

/-- The lattice Laplace functionals converge to the Poisson expression for
every nonnegative compactly supported continuous test on the cube. -/
theorem lattice_laplace_functional_limit {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P)
    (f : Test d) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun n : ℕ+ => ∫ ω, Real.exp (-(zeta n ω).eval f) ∂P.toMeasure)
      atTop (𝓝 (Real.exp (-(∫ x, (1-Real.exp (-f x)) ∂boxIntensity d)))) := by
  classical
  obtain ⟨z,hz⟩ := test_zero_below_height f
  let U := (univ : Set (Cube d)) ×ˢ Ioi (z : WithTop ℝ)
  let M := Real.exp (-z)
  have hM : 0 < M := Real.exp_pos _
  have hU : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioi
  have hzero (x) (hx : x ∉ U) : f x = 0 :=
    hz x (le_of_not_gt fun h => hx ⟨mem_univ _,h⟩)
  have : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  have hmass : boxIntensity d U = ENNReal.ofReal M := by
    dsimp only [U,M]
    rw [boxIntensity, Measure.prod_prod, measure_univ, one_mul, heightIntensity_Ioi]
  have hmassReal : (boxIntensity d).real U = M := by
    rw [Measure.real, hmass, ENNReal.toReal_ofReal hM.le]
  have hcut : cubeRectangle (fun _ : Fin d => -1) (fun _ => 1) = univ := by
    ext x
    refine iff_true_intro fun i _ => ⟨?_,(x i).2.2⟩
    exact (by norm_num : (-1 : ℝ) < 0).trans_le (x i).2.1
  have hcount : Tendsto (fun n : ℕ+ => ∫ ω, (zeta n ω).μ.real U ∂P.toMeasure)
      atTop (𝓝 M) := by
    rw [← hmassReal]
    simpa only [U, hcut, Ioc_top] using
      (lattice_box_firstMoment hd hP (fun _ => -1) (fun _ => 1) z ⊤ le_top)
  have hi : Integrable (fun x => 1-Real.exp (-f x)) (boxIntensity d) := by
    refine ((integrable_indicator_iff hU).mpr
      (integrableOn_const (C := (1 : ℝ)) (by rw [hmass]; exact ENNReal.ofReal_ne_top))).mono'
      (measurable_const.sub (Real.continuous_exp.measurable.comp f.continuous.measurable.neg)
        |>.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x))))]
      exact sub_le_self _ (Real.exp_pos _).le
    · simp [hzero x hx, indicator_of_notMem hx]
  refine lattice_laplace_of_partition_approximations hd hP _ _ M hM.le fun δ hδ => ?_
  let ε := δ/(M+1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  have heq : ε*(M+1) = δ := div_mul_cancel₀ _ (by linarith)
  obtain ⟨h,k,hh,hk,N,hsmall⟩ :=
    exists_rectangleMesh_small_oscillation f.continuous z hδ hε
  let F := rectangleMesh d h N
  let A := rectangleMeshCell (d := d) z h k N
  have hcover : (⋃ j ∈ F, A j) = U := iUnion_rectangleMeshCell hh hk N
  have hm (j) (_ : j ∈ F) := measurableSet_rectangleMeshCell z h k N j
  have hdisj := rectangleMeshCell_disjoint (d := d) (z := z) hh.le hk.le N
  obtain ⟨w,hw,herr⟩ := exists_partition_weights F A f hf (fun j hj => (hsmall j hj).2)
  refine ⟨(Fin d → ℤ) × ℕ, inferInstance, F,
    (fun j i => (↑(j.1 i - 1 : ℤ) : ℝ)*h), (fun j i => (j.1 i : ℝ)*h),
    (fun j => heightMeshLower z k j.2), (fun j => heightMeshUpper z k N j.2), z,w,
    fun j _ => heightMeshLower_le_upper z k hk.le N j.2, hdisj,
    fun j _ => le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j.2) hk.le),
    fun j _ => hw j, fun j hj => (hsmall j hj).1,
    (rectangleMesh_total_intensity hh hk N).le, ?_, ?_⟩
  · have hb := poisson_partition_integral_error (boxIntensity d) F A w hm hdisj
      (by rw [hcover,hmass]; exact ENNReal.ofReal_ne_top) hi hf (fun j _ => hw j)
      (by rw [hcover]; exact hzero) herr
    rw [hcover, hmassReal] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (by linarith : M ≤ M+1) hε.le).trans_eq heq)
  · filter_upwards [hcount.eventually_lt_const (show M < M+1 by linarith)] with n hn
    have hb := lattice_partition_integral_error (P := P) n F A w hm hdisj hf (fun j _ => hw j)
      (by rw [hcover]; exact hzero) herr
    rw [hcover] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hn.le hε.le).trans_eq heq)

end ZeroAverageGFF
