module
public import ZeroAverageGFF.LatticeVoid

/-! # Finite partitions in the point-process convergence criterion -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ZeroAverageGFF

/-- All-zero probabilities on subfamilies determine the law of the
occupied cells, by successively separating zero from nonzero cells. -/
theorem occupancy_pattern_limit {Ω J : Type} [MeasurableSpace Ω] [DecidableEq J]
    (P : ProbabilityMeasure Ω) (F : Finset J) (E : ℕ+ → J → Set Ω)
    (hE : ∀ n j, MeasurableSet (E n j)) (r : J → ℝ)
    (hvoid : ∀ Z ⊆ F, Tendsto (fun n : ℕ+ => prob P {ω | ∀ j ∈ Z, ω ∉ E n j})
      atTop (𝓝 (Real.exp (-∑ j ∈ Z, r j)))) :
    ∀ Z O : Finset J, Z ⊆ F → O ⊆ F → Disjoint Z O →
      Tendsto (fun n : ℕ+ => prob P {ω | (∀ j ∈ Z, ω ∉ E n j) ∧ (∀ j ∈ O, ω ∈ E n j)})
        atTop (𝓝 (Real.exp (-∑ j ∈ Z, r j) * ∏ j ∈ O, (1-Real.exp (-r j)))) := by
  intro Z O
  induction O using Finset.induction_on generalizing Z with
  | empty =>
    intro hZ _ _
    simpa using hvoid Z hZ
  | insert i O hi ih =>
    intro hZ hO hd
    have hiF : i ∈ F := hO (Finset.mem_insert_self _ _)
    have hOF : O ⊆ F := (Finset.subset_insert _ _).trans hO
    have hiZ : i ∉ Z := fun hz => Finset.disjoint_left.mp hd hz (Finset.mem_insert_self _ _)
    have hd' : Disjoint Z O := hd.mono_right (Finset.subset_insert _ _)
    have hdi : Disjoint (insert i Z) O := by
      apply Finset.disjoint_left.mpr
      intro j hj hjo
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi hjo
      · exact Finset.disjoint_left.mp hd' hj hjo
    have hZi : insert i Z ⊆ F := Finset.insert_subset_iff.mpr ⟨hiF,hZ⟩
    have h := (ih Z hZ hOF hd').sub (ih (insert i Z) hZi hOF hdi)
    rw [Finset.prod_insert hi]
    rw [Finset.sum_insert hiZ, neg_add, Real.exp_add] at h
    have halg : Real.exp (-∑ j ∈ Z, r j) * ((1-Real.exp (-r i)) * ∏ j ∈ O, (1-Real.exp (-r j))) =
        Real.exp (-∑ j ∈ Z, r j) * (∏ j ∈ O, (1-Real.exp (-r j))) -
          Real.exp (-r i) * Real.exp (-∑ j ∈ Z, r j) * (∏ j ∈ O, (1-Real.exp (-r j))) := by ring
    rw [halg]
    apply h.congr'
    filter_upwards with n
    let A := {ω | (∀ j ∈ Z, ω ∉ E n j) ∧ (∀ j ∈ O, ω ∈ E n j)}
    let B := {ω | (∀ j ∈ insert i Z, ω ∉ E n j) ∧ (∀ j ∈ O, ω ∈ E n j)}
    have hb : B = A ∩ (E n i)ᶜ := by
      ext ω
      simp only [A,B,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_compl_iff,Finset.forall_mem_insert]
      tauto
    have hmA : MeasurableSet A := by
      rw [show A = (⋂ j ∈ Z, (E n j)ᶜ) ∩ ⋂ j ∈ O, E n j by ext ω; simp [A]]
      exact (MeasurableSet.biInter Z.countable_toSet fun j _ => (hE n j).compl).inter
        (MeasurableSet.biInter O.countable_toSet fun j _ => hE n j)
    have hB : MeasurableSet B := by rw [hb]; exact hmA.inter (hE n i).compl
    have hba : B ⊆ A := fun _ hω => ⟨fun j hj => hω.1 j (Finset.mem_insert_of_mem hj),hω.2⟩
    have he : {ω | (∀ j ∈ Z, ω ∉ E n j) ∧ (∀ j ∈ insert i O, ω ∈ E n j)} = sdiff A B := by
      rw [hb]
      ext ω
      simp only [A,Set.mem_ofPred_eq,Finset.forall_mem_insert,Set.mem_sdiff,
        Set.mem_inter_iff,Set.mem_compl_iff]
      tauto
    change prob P A - prob P B = _
    rw [he]
    exact (measureReal_sdiff hba hB (measure_ne_top _ _)).symm

/-- On each cell a second point costs at least one unit of the difference
between the mean count and the probability of occupancy. -/
theorem collision_prob_le_firstMoment_sub_occupancy {Ω J : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Finset J) (X : J → Ω → ℕ)
    (hm : ∀ j ∈ F, Measurable (X j))
    (hi : ∀ j ∈ F, Integrable (fun ω => (X j ω : ℝ)) P.toMeasure) :
    prob P (⋃ j ∈ F, {ω | 2 ≤ X j ω}) ≤
      ∑ j ∈ F, ((∫ ω, (X j ω : ℝ) ∂P.toMeasure) - (1-prob P {ω | X j ω=0})) := by
  apply (measureReal_biUnion_finset_le F _).trans
  apply Finset.sum_le_sum
  intro j hj
  let A := {ω | 2 ≤ X j ω}
  let Z := {ω | X j ω = 0}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hm j hj)
  have hZ : MeasurableSet Z := hm j hj (measurableSet_singleton 0)
  have hsub : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P.toMeasure ≤
      ∫ ω, (X j ω : ℝ) - Zᶜ.indicator (fun _ => (1 : ℝ)) ω ∂P.toMeasure := by
    apply integral_mono ((integrable_const _).indicator hA)
      ((hi j hj).sub ((integrable_const _).indicator hZ.compl))
    intro ω
    change A.indicator (fun _ => (1 : ℝ)) ω ≤ (X j ω : ℝ) - Zᶜ.indicator (fun _ => (1 : ℝ)) ω
    by_cases h : X j ω = 0
    · have hAZ : ω ∉ A := by change ¬ 2 ≤ X j ω; omega
      have hZZ : ω ∉ Zᶜ := not_not_intro h
      simp only [indicator_of_notMem hAZ, indicator_of_notMem hZZ, h, Nat.cast_zero, sub_zero, le_refl]
    · have hp : (1 : ℝ) ≤ X j ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      rw [indicator_of_mem (show ω ∈ Zᶜ from h)]
      by_cases hh : ω ∈ A
      · rw [indicator_of_mem hh]
        have h2 : (2 : ℝ) ≤ X j ω := by exact_mod_cast (show 2 ≤ X j ω from hh)
        linarith only [h2]
      · rw [indicator_of_notMem hh]
        linarith only [hp]
  rw [integral_indicator_const (1 : ℝ) hA,
    integral_sub (hi j hj) ((integrable_const _).indicator hZ.compl),
    integral_indicator_const (1 : ℝ) hZ.compl,
    smul_eq_mul, smul_eq_mul, mul_one,mul_one,
    measureReal_compl hZ] at hsub
  simpa [prob, A, Z, Measure.real] using hsub

/-- A quantitative form of the collision control in the convergence
criterion. For a fine partition the right side is small. -/
theorem eventual_collision_bound {Ω J : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Finset J) (X : ℕ+ → J → Ω → ℕ)
    (hm : ∀ n j, j ∈ F → Measurable (X n j))
    (hi : ∀ n j, j ∈ F → Integrable (fun ω => (X n j ω : ℝ)) P.toMeasure)
    (r : J → ℝ)
    (hmean : ∀ j ∈ F, Tendsto (fun n : ℕ+ => ∫ ω, (X n j ω : ℝ) ∂P.toMeasure)
      atTop (𝓝 (r j)))
    (hvoid : ∀ j ∈ F, Tendsto (fun n : ℕ+ => prob P {ω | X n j ω=0})
      atTop (𝓝 (Real.exp (-r j)))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ+ in atTop,
      prob P (⋃ j ∈ F, {ω | 2 ≤ X n j ω}) ≤
        (∑ j ∈ F, (r j-(1-Real.exp (-r j)))) + ε := by
  intro ε hε
  have h := tendsto_finsetSum F fun j hj =>
    (hmean j hj).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub (hvoid j hj))
  filter_upwards [h.eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))]
    with n hn
  exact (collision_prob_le_firstMoment_sub_occupancy P F (X n) (hm n) (hi n)).trans hn

/-- The finite-partition Laplace functional with occupancies replacing
counts follows directly by expanding into simultaneous void events. -/
theorem occupancy_laplace_limit {Ω J : Type} [MeasurableSpace Ω] [DecidableEq J]
    (P : ProbabilityMeasure Ω) (F : Finset J) (E : ℕ+ → J → Set Ω)
    (hE : ∀ n j, MeasurableSet (E n j)) (r w : J → ℝ)
    (hvoid : ∀ Z ⊆ F, Tendsto (fun n : ℕ+ => prob P {ω | ∀ j ∈ Z, ω ∉ E n j})
      atTop (𝓝 (Real.exp (-∑ j ∈ Z, r j)))) :
    Tendsto (fun n : ℕ+ =>
      ∫ ω, ∏ j ∈ F, (by classical exact if ω ∈ E n j then Real.exp (-w j) else 1) ∂P.toMeasure)
      atTop (𝓝 (∏ j ∈ F, (Real.exp (-w j) + (1-Real.exp (-w j))*Real.exp (-r j)))) := by
  classical
  let q (j : J) := Real.exp (-w j)
  let c (Z : Finset J) := (∏ j ∈ Z, (1-q j)) * ∏ j ∈ F \ Z, q j
  let V (n : ℕ+) (Z : Finset J) := {ω | ∀ j ∈ Z, ω ∉ E n j}
  have hV (n : ℕ+) (Z : Finset J) : MeasurableSet (V n Z) := by
    have he : V n Z = ⋂ j ∈ Z, (E n j)ᶜ := by ext ω; simp [V]
    rw [he]
    exact MeasurableSet.biInter Z.countable_toSet fun j _ => (hE n j).compl
  have h := tendsto_finsetSum F.powerset (fun Z hZ =>
    (hvoid Z (Finset.mem_powerset.mp hZ)).const_mul (c Z))
  have hlim : (∑ Z ∈ F.powerset, c Z * Real.exp (-∑ j ∈ Z, r j)) =
      ∏ j ∈ F, (q j + (1-q j)*Real.exp (-r j)) := by
    simp_rw [add_comm (q _)]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro Z hZ
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    dsimp [c]
    ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards with n
  have hfun (ω : Ω) : (∏ j ∈ F, (if ω ∈ E n j then q j else 1)) =
      ∑ Z ∈ F.powerset, c Z * (V n Z).indicator (fun _ => (1 : ℝ)) ω := by
    have he (j : J) : (if ω ∈ E n j then q j else 1) =
        (1-q j)*((E n j)ᶜ.indicator (fun _ => (1 : ℝ)) ω) + q j := by
      by_cases hj : ω ∈ E n j <;> simp [hj]
    simp_rw [he]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro Z hZ
    rw [Finset.prod_mul_distrib]
    have hi : (∏ j ∈ Z, ((E n j)ᶜ.indicator (fun _ => (1 : ℝ)) ω)) =
        (V n Z).indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hω : ω ∈ V n Z
      · rw [indicator_of_mem hω]
        exact Finset.prod_eq_one fun j hj => indicator_of_mem (show ω ∉ E n j from hω j hj) _
      · rw [indicator_of_notMem hω]
        have hω' : ∃ j ∈ Z, ω ∈ E n j := by simpa [V, not_forall] using hω
        obtain ⟨j,hj,hwj⟩ := hω'
        exact Finset.prod_eq_zero hj (indicator_of_notMem (show ω ∉ (E n j)ᶜ from not_not_intro hwj) _)
    rw [hi]
    dsimp [c]
    ring
  change (∑ Z ∈ F.powerset, c Z * prob P (V n Z)) =
    ∫ ω, ∏ j ∈ F, (if ω ∈ E n j then q j else 1) ∂P.toMeasure
  simp_rw [hfun]
  rw [integral_finsetSum _ (fun Z _ => ((integrable_const _).indicator (hV n Z)).const_mul _)]
  simp_rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hV n _), smul_eq_mul, mul_one]
  rfl

/-- Replacing counts by occupancy indicators changes a nonnegative
partition Laplace test by at most the probability of a collision. -/
theorem partition_laplace_error_le_collision {Ω J : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Finset J) (X : J → Ω → ℕ)
    (hm : ∀ j ∈ F, Measurable (X j)) (w : J → ℝ) (hw : ∀ j ∈ F, 0 ≤ w j) :
    |(∫ ω, Real.exp (-(∑ j ∈ F, w j * (X j ω : ℝ))) ∂P.toMeasure) -
      (∫ ω, ∏ j ∈ F, (by classical exact if 0 < X j ω then Real.exp (-w j) else 1)
        ∂P.toMeasure)| ≤ prob P (⋃ j ∈ F, {ω | 2 ≤ X j ω}) := by
  classical
  let f (ω : Ω) := Real.exp (-(∑ j ∈ F, w j * (X j ω : ℝ)))
  let g (ω : Ω) := ∏ j ∈ F, (if 0 < X j ω then Real.exp (-w j) else 1)
  let C := ⋃ j ∈ F, {ω | 2 ≤ X j ω}
  have hC : MeasurableSet C := MeasurableSet.biUnion F.countable_toSet fun j hj =>
    measurableSet_le measurable_const (hm j hj)
  have hf (ω) : 0 ≤ f ω ∧ f ω ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (Nat.cast_nonneg _)))⟩
  have hgj (ω) (j) (hj : j ∈ F) :
      0 ≤ (if 0 < X j ω then Real.exp (-w j) else 1) ∧
      (if 0 < X j ω then Real.exp (-w j) else 1) ≤ 1 := by
    split
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw j hj))⟩
    · norm_num
  have hg (ω) : 0 ≤ g ω ∧ g ω ≤ 1 := by
    dsimp [g]
    exact ⟨Finset.prod_nonneg fun j hj => (hgj ω j hj).1,
      Finset.prod_le_one₀ (fun j hj => (hgj ω j hj).1) (fun j hj => (hgj ω j hj).2)⟩
  have hfm : Measurable f := Real.continuous_exp.measurable.comp
    (Finset.measurable_sum F fun j hj => measurable_const.mul
      ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp (hm j hj))).neg
  have hgm : Measurable g := Finset.measurable_prod F fun j hj =>
    measurable_const.ite (measurableSet_lt measurable_const (hm j hj)) measurable_const
  have hfi : Integrable f P.toMeasure :=
    (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa only [Real.norm_of_nonneg (hf ω).1] using (hf ω).2)
  have hgi : Integrable g P.toMeasure :=
    (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa only [Real.norm_of_nonneg (hg ω).1] using (hg ω).2)
  have he (ω : Ω) : |f ω-g ω| ≤ C.indicator (fun _ => (1 : ℝ)) ω := by
    by_cases hω : ω ∈ C
    · rw [indicator_of_mem hω, abs_le]
      constructor <;> linarith only [(hf ω).1,(hf ω).2,(hg ω).1,(hg ω).2]
    · rw [indicator_of_notMem hω]
      have hh : f ω = g ω := by
        simp only [f, g]
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        apply Finset.prod_congr rfl
        intro j hj
        have hj' : ¬ 2 ≤ X j ω := fun h => hω (Set.mem_iUnion₂.mpr ⟨j,hj,h⟩)
        have hh : X j ω = 0 ∨ X j ω = 1 := by omega
        rcases hh with hh | hh <;> simp [hh]
      rw [hh,sub_self,abs_zero]
  change |(∫ ω, f ω ∂P.toMeasure) - (∫ ω, g ω ∂P.toMeasure)| ≤ prob P C
  rw [← integral_sub hfi hgi, ← show (∫ ω, C.indicator (fun _ => (1 : ℝ)) ω ∂P.toMeasure) =
      prob P C by
        rw [integral_indicator_const (1 : ℝ) hC]
        simp [prob]]
  exact (show |∫ ω, f ω-g ω ∂P.toMeasure| ≤ (∫ ω, |f ω-g ω| ∂P.toMeasure) from by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => f ω-g ω)).trans
      (integral_mono (hfi.sub hgi).abs ((integrable_const _).indicator hC) he)

/-- The finite lattice count in a set, before coercion to the point
measure's extended nonnegative value. -/
def latticeBoxCount {d : ℕ} (n : ℕ+) (A : Set (BoxE d)) (ω : Lattice d → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Torus d n =>
    (cubePosition x, (mark d n (ω (liftSite x)) : WithTop ℝ)) ∈ A)).card

theorem latticeBoxCount_measurable {d : ℕ} (n : ℕ+) {A : Set (BoxE d)} (hA : MeasurableSet A) :
    Measurable (latticeBoxCount n A) := by
  classical
  have he (ω : Lattice d → ℝ) : latticeBoxCount n A ω =
      ∑ x : Torus d n, (if (cubePosition x, (mark d n (ω (liftSite x)) : WithTop ℝ)) ∈ A then 1 else 0) := by
    simp only [latticeBoxCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [funext he]
  apply Finset.measurable_sum
  intro x _
  have hm : Measurable (fun ω : Lattice d → ℝ =>
      (cubePosition x, (mark d n (ω (liftSite x)) : WithTop ℝ))) :=
    measurable_const.prodMk (WithTop.measurable_coe.comp (by unfold mark; fun_prop))
  exact measurable_const.ite (hm hA) measurable_const

theorem latticeBoxCount_eq {d : ℕ} (n : ℕ+) {A : Set (BoxE d)} (hA : MeasurableSet A)
    (ω : Lattice d → ℝ) :
    (latticeBoxCount n A ω : ℝ≥0∞) = (zeta n ω).μ A := by
  classical
  simp only [latticeBoxCount, zeta, PointMeasure.atoms, sum_apply,
    Measure.dirac_apply' _ hA, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    indicator_apply, Pi.one_apply]
  apply Finset.sum_congr rfl
  intro x _
  split <;> norm_num

/-- On a disjoint rectangle partition, the lattice Laplace tests are
asymptotically within the collision budget of the occupancy product. -/
theorem lattice_partition_laplace_bound {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) {J : Type} [DecidableEq J]
    (F : Finset J) (a b : J → Fin d → ℝ) (s : J → ℝ) (t : J → WithTop ℝ)
    (hst : ∀ j ∈ F, (s j : WithTop ℝ) ≤ t j)
    (hdj : (F : Set J).PairwiseDisjoint
      (fun j => cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)))
    (z : ℝ) (hz : ∀ j ∈ F, z ≤ s j) (w : J → ℝ) (hw : ∀ j ∈ F, 0 ≤ w j) :
    let A (j : J) := cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)
    let r (j : J) := (boxIntensity d).real (A j)
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ+ in atTop,
      |(∫ ω, Real.exp (-(∑ j ∈ F, w j * (zeta n ω).μ.real (A j))) ∂P.toMeasure) -
        (∏ j ∈ F, (Real.exp (-w j) + (1-Real.exp (-w j))*Real.exp (-r j)))| ≤
        (∑ j ∈ F, (r j-(1-Real.exp (-r j)))) + ε := by
  classical
  let A (j : J) := cubeRectangle (a j) (b j) ×ˢ Ioc (s j : WithTop ℝ) (t j)
  let r (j : J) := (boxIntensity d).real (A j)
  let X (n : ℕ+) (j : J) := latticeBoxCount n (A j)
  have hA (j : J) : MeasurableSet (A j) := (measurableSet_cubeRectangle _ _).prod measurableSet_Ioc
  have hm (n) (j) : Measurable (X n j) := latticeBoxCount_measurable n (hA j)
  have he (n) (j) (ω) : (X n j ω : ℝ) = (zeta n ω).μ.real (A j) := by
    unfold Measure.real
    rw [← latticeBoxCount_eq n (hA j), ENNReal.toReal_natCast]
  have hz₀ (n j ω) : X n j ω=0 ↔ (zeta n ω).μ (A j)=0 := by
    rw [← latticeBoxCount_eq n (hA j)]
    exact_mod_cast (Iff.rfl : X n j ω = 0 ↔ X n j ω = 0)
  have hi (n) (j) : Integrable (fun ω => (X n j ω : ℝ)) P.toMeasure := by
    apply (integrable_const (Fintype.card (Torus d n) : ℝ)).mono'
      ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ))).comp (hm n j)).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      change ‖(X n j ω : ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hcard : X n j ω ≤ Fintype.card (Torus d n) := by
        unfold X latticeBoxCount
        exact Finset.card_le_univ _
      exact_mod_cast hcard
  have hmean (j) (hj : j ∈ F) : Tendsto (fun n => ∫ ω, (X n j ω : ℝ) ∂P.toMeasure)
      atTop (𝓝 (r j)) := by
    simp_rw [he]
    exact lattice_box_firstMoment hd hP (a j) (b j) (s j) (t j) (hst j hj)
  have hvoid (Z : Finset J) (hZF : Z ⊆ F) :
      Tendsto (fun n => prob P {ω | ∀ j ∈ Z, ¬ 0 < X n j ω})
        atTop (𝓝 (Real.exp (-∑ j ∈ Z, r j))) := by
    apply (lattice_joint_rectangle_void_limit hd hP Z a b s t
      (fun j hj => hst j (hZF hj)) (fun i hi j hj hij => hdj (hZF hi) (hZF hj) hij) z
      (fun j hj => hz j (hZF hj))).congr'
    filter_upwards with n
    congr 1
    ext ω
    simp only [not_lt, Nat.le_zero, hz₀]
    rfl
  have hsingle (j) (hj : j ∈ F) : Tendsto (fun n => prob P {ω | X n j ω=0})
      atTop (𝓝 (Real.exp (-r j))) := by
    simpa only [Finset.mem_singleton, forall_eq, Finset.sum_singleton, not_lt, Nat.le_zero] using
      hvoid {j} (Finset.singleton_subset_iff.mpr hj)
  dsimp only
  intro ε hε
  have hp := occupancy_laplace_limit P F (fun n j => {ω | 0 < X n j ω})
    (fun n j => measurableSet_lt measurable_const (hm n j)) r w hvoid
  have hδ : 0 < ε/2 := by positivity
  filter_upwards [eventual_collision_bound P F X (fun n j _ => hm n j) (fun n j _ => hi n j)
      r hmean hsingle (ε/2) hδ, (Metric.tendsto_nhds.mp hp) (ε/2) hδ]
    with n hc hp'
  simp only [Real.dist_eq] at hp'
  change |(∫ ω, Real.exp (-(∑ j ∈ F, w j * (zeta n ω).μ.real (A j))) ∂P.toMeasure) -
    (∏ j ∈ F, (Real.exp (-w j) + (1-Real.exp (-w j))*Real.exp (-r j)))| ≤
      (∑ j ∈ F, (r j-(1-Real.exp (-r j)))) + ε
  simp_rw [← he]
  let A₁ := ∫ ω, Real.exp (-(∑ j ∈ F, w j * (X n j ω : ℝ))) ∂P.toMeasure
  let B₁ := ∫ ω, ∏ j ∈ F, (if 0 < X n j ω then Real.exp (-w j) else 1) ∂P.toMeasure
  let C₁ := ∏ j ∈ F, (Real.exp (-w j) + (1-Real.exp (-w j))*Real.exp (-r j))
  have h₁ : |A₁-B₁| ≤ (∑ j ∈ F, (r j-(1-Real.exp (-r j)))) + ε/2 :=
    (partition_laplace_error_le_collision P F (X n) (fun j _ => hm n j) w hw).trans hc
  have h₂ : |B₁-C₁| ≤ ε/2 := by
    have hp'' : |(∫ ω, ∏ j ∈ F, @ite ℝ (ω ∈ {ω | 0 < X n j ω})
        (Classical.propDecidable _) (Real.exp (-w j)) 1 ∂P.toMeasure) - C₁| < ε/2 := hp'
    have hI : (∫ ω, ∏ j ∈ F, @ite ℝ (ω ∈ {ω | 0 < X n j ω})
        (Classical.propDecidable _) (Real.exp (-w j)) 1 ∂P.toMeasure) = B₁ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : 0 < X n j ω <;> simp [hj]
    rw [hI] at hp''
    exact hp''.le
  change |A₁-C₁| ≤ _
  exact (abs_sub_le A₁ B₁ C₁).trans (by linarith only [h₁,h₂])

end ZeroAverageGFF
