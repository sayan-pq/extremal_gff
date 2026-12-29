module
public import ZeroAverageGFF.HeightCutoff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Uniform approximation on compact slabs -/

@[expose] public section
noncomputable section
open Set
open scoped CompactlySupported

namespace ZeroAverageGFF

def HeightLipschitz {d : ℕ} (f : BoxE d → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : Cube d) (z w : ℝ), |f (u,z) - f (u,w)| ≤ L * |z-w|

def BoundedHeightLipschitz {d : ℕ} (f : BoxE d → ℝ) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ p, |f p| ≤ B) ∧ HeightLipschitz f

theorem boundedHeightLipschitz_const (d : ℕ) (c : ℝ) :
    BoundedHeightLipschitz (fun _ : BoxE d => c) :=
  ⟨⟨|c|, abs_nonneg _, fun _ => le_rfl⟩, ⟨0, le_rfl, by simp⟩⟩

theorem boundedHeightLipschitz_add {d : ℕ} {f g : BoxE d → ℝ}
    (hf : BoundedHeightLipschitz f) (hg : BoundedHeightLipschitz g) :
    BoundedHeightLipschitz (fun p => f p + g p) := by
  obtain ⟨⟨B, hB, hb⟩, L, hL, hl⟩ := hf
  obtain ⟨⟨C, hC, hc⟩, M, hM, hm⟩ := hg
  refine ⟨⟨B+C, add_nonneg hB hC, fun p => (abs_add_le _ _).trans (add_le_add (hb p) (hc p))⟩,
    L+M, add_nonneg hL hM, fun u z w => ?_⟩
  rw [show f (u,z) + g (u,z) - (f (u,w) + g (u,w)) =
    (f (u,z) - f (u,w)) + (g (u,z) - g (u,w)) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hl u z w) (hm u z w))

theorem boundedHeightLipschitz_mul {d : ℕ} {f g : BoxE d → ℝ}
    (hf : BoundedHeightLipschitz f) (hg : BoundedHeightLipschitz g) :
    BoundedHeightLipschitz (fun p => f p * g p) := by
  obtain ⟨⟨B, hB, hb⟩, L, hL, hl⟩ := hf
  obtain ⟨⟨C, hC, hc⟩, M, hM, hm⟩ := hg
  refine ⟨⟨B*C, by positivity, fun p => ?_⟩, B*M + L*C, by positivity, fun u z w => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hb p) (hc p) (abs_nonneg _) hB
  rw [show f (u,z) * g (u,z) - f (u,w) * g (u,w) =
    f (u,z) * (g (u,z) - g (u,w)) + (f (u,z) - f (u,w)) * g (u,w) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, add_mul]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul (hb _) (hm u z w) (abs_nonneg _) hB
  · rw [mul_right_comm L C]
    exact mul_le_mul (hl u z w) (hc _) (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))

def heightAlgebra (d : ℕ) : Subalgebra ℝ C(BoxE d, ℝ) where
  carrier := {f | BoundedHeightLipschitz f}
  zero_mem' := boundedHeightLipschitz_const d 0
  one_mem' := boundedHeightLipschitz_const d 1
  add_mem' := boundedHeightLipschitz_add
  mul_mem' := boundedHeightLipschitz_mul
  algebraMap_mem' := boundedHeightLipschitz_const d

theorem heightRamp_bound (a : ℝ) (z : WithTop ℝ) : |heightRamp a z| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  rcases eq_or_ne z ⊤ with rfl | hn
  · simp [heightRamp]
  obtain ⟨w, rfl⟩ := WithTop.ne_top_iff_exists.mp hn
  simp only [heightRamp, heightClip_coe, max_le_iff]
  exact ⟨by linarith [min_le_right w (a + 1)], zero_le_one⟩

theorem heightAlgebra_separates (d : ℕ) : (heightAlgebra d).SeparatesPoints := by
  intro x y hxy
  by_cases hp : x.1 = y.1
  · have hq : x.2 ≠ y.2 := fun h => hxy (Prod.ext hp h)
    have sep (v w : BoxE d) (hvw : v.2 < w.2) :
        ∃ g : C(BoxE d, ℝ), g ∈ heightAlgebra d ∧ g v ≠ g w := by
      obtain ⟨a, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hvw)
      let g := (heightCutoff d a).toContinuousMap
      have hg : g ∈ heightAlgebra d := by
        exact ⟨⟨1, zero_le_one, fun p => heightRamp_bound a p.2⟩,
          (isTest_heightCutoff d a).2.2⟩
      refine ⟨g, hg, ?_⟩
      change heightRamp a v.2 ≠ heightRamp a w.2
      rw [heightRamp_zero (hr ▸ le_rfl)]
      rcases eq_or_ne w.2 ⊤ with hw | hw
      · simp [hw, heightRamp]
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hw
      rw [← hb] at hvw ⊢
      rw [← hr] at hvw
      have hab := WithTop.coe_lt_coe.mp hvw
      simp only [heightRamp, heightClip_coe]
      exact ne_of_lt (lt_max_of_lt_left (sub_pos.mpr (lt_min hab (by linarith))))
    rcases lt_or_gt_of_ne hq with h | h
    · obtain ⟨g, hg, hs⟩ := sep x y h
      exact ⟨g, ⟨g, hg, rfl⟩, hs⟩
    · obtain ⟨g, hg, hs⟩ := sep y x h
      exact ⟨g, ⟨g, hg, rfl⟩, hs.symm⟩
  · obtain ⟨i, hi⟩ := not_forall.mp (fun hin : ∀ i, x.1 i = y.1 i => hp (funext hin))
    let g : C(BoxE d, ℝ) := ⟨fun p => (p.1 i : ℝ),
      continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst)⟩
    refine ⟨g, ⟨g, ?_, rfl⟩, fun hh => hi (Subtype.ext hh)⟩
    refine ⟨⟨1, zero_le_one, fun p => ?_⟩, ⟨0, le_rfl, by simp [g]⟩⟩
    exact (abs_of_nonneg (p.1 i).property.1).trans_le (p.1 i).property.2

theorem approximate_on_slab {d : ℕ} (f : Test d) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(BoxE d, ℝ), BoundedHeightLipschitz g ∧
      ∀ x ∈ slab d a, |g x - f x| < ε := by
  obtain ⟨g, hg, ha⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (heightAlgebra_separates d) f.toContinuousMap (isCompact_slab d a) hε
  exact ⟨g, hg, fun x hx => by exact Real.norm_eq_abs _ ▸ ha x hx⟩


/-- Countably many global bounded height-Lipschitz functions suffice for
uniform approximation on any fixed slab. -/
theorem exists_slab_approximants (d : ℕ) (a : ℝ) :
    ∃ G : ℕ → C(BoxE d, ℝ), (∀ k, BoundedHeightLipschitz (G k)) ∧
      ∀ (f : Test d) (ε : ℝ), 0 < ε →
        ∃ k, ∀ x ∈ slab d a, |G k x - f x| < ε := by
  have : CompactSpace (slab d a) := isCompact_iff_compactSpace.mp (isCompact_slab d a)
  let restrict : C(BoxE d, ℝ) → C(slab d a, ℝ) := fun g => g.comp ⟨Subtype.val, continuous_subtypeVal⟩
  let S := restrict '' (heightAlgebra d : Set C(BoxE d, ℝ))
  have : Nonempty S := ⟨⟨restrict 0, ⟨0, (heightAlgebra d).zero_mem, rfl⟩⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq S
  have hG (k : ℕ) : ∃ g ∈ heightAlgebra d, restrict g = (u k).1 := (u k).2
  choose G hG he using hG
  refine ⟨G, hG, fun f ε hε => ?_⟩
  obtain ⟨g, hg, hf⟩ := approximate_on_slab f a (half_pos hε)
  let gS : S := ⟨restrict g, ⟨g, hg, rfl⟩⟩
  obtain ⟨k, hk⟩ := hu.exists_dist_lt gS (half_pos hε)
  refine ⟨k, fun x hx => ?_⟩
  have hk' : dist (restrict g) (restrict (G k)) < ε / 2 := by
    rw [he]
    exact hk
  have hb := (ContinuousMap.dist_lt_iff (half_pos hε)).mp hk' ⟨x, hx⟩
  change dist (g x) (G k x) < ε / 2 at hb
  rw [dist_comm, Real.dist_eq] at hb
  have ht := abs_add_le (G k x - g x) (g x - f x)
  rw [sub_add_sub_cancel] at ht
  linarith [hf x hx]


def cutoffApprox {d : ℕ} (a : ℝ) (g : C(BoxE d, ℝ)) : Test d where
  toFun x := max (g x) 0 * heightCutoff d a x
  continuous_toFun := (g.continuous.max continuous_const).mul (heightCutoff d a).continuous
  hasCompactSupport' := (heightCutoff d a).hasCompactSupport'.mul_left

theorem cutoffApprox_isTest {d : ℕ} (a : ℝ) {g : C(BoxE d, ℝ)}
    (hg : BoundedHeightLipschitz g) : IsTest (cutoffApprox a g) := by
  have hcut := isTest_heightCutoff d a
  refine ⟨fun x => mul_nonneg (le_max_right _ _) (hcut.1 x),
    ⟨a, fun u z hz => mul_eq_zero_of_right _ (heightRamp_zero (WithTop.coe_le_coe.mpr hz))⟩, ?_⟩
  have hm : BoundedHeightLipschitz (fun x => max (g x) 0) := by
    obtain ⟨⟨B, hB, hb⟩, L, hL, hl⟩ := hg
    refine ⟨⟨B, hB, fun x => ?_⟩, L, hL, fun u z w => ?_⟩
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hb x)) hB
    · have hlip : LipschitzWith (Real.toNNReal L) (fun z : ℝ => g (u,z)) := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        simpa only [Real.dist_eq, Real.coe_toNNReal _ hL] using hl u x y
      have hh := (hlip.max (LipschitzWith.const 0)).dist_le_mul z w
      simpa only [max_zero, Real.dist_eq, Real.coe_toNNReal _ hL] using hh
  exact (boundedHeightLipschitz_mul hm
    ⟨⟨1, zero_le_one, fun p => heightRamp_bound a p.2⟩, hcut.2.2⟩).2

theorem exists_vague_embedding (d : ℕ) : ∃ h : ℕ → Test d,
    (∀ i, IsTest (h i)) ∧ Topology.IsEmbedding (fun (μ : BoxProcess d) i => μ.eval (h i)) := by
  let a (n : ℕ) : ℝ := -(n : ℝ) - 1
  choose G hG happrox using fun n : ℕ => exists_slab_approximants d (a n)
  let h : ℕ → Test d := fun i =>
    match Encodable.decode (α := ℕ ⊕ (ℕ × ℕ)) i with
    | some (.inr (n,k)) => cutoffApprox (a n) (G n k)
    | some (.inl n) => heightCutoff d (a n)
    | none => heightCutoff d (a 0)
  refine ⟨h, ?_, eval_embedding_of_approximation h ?_⟩
  · intro i
    unfold h
    split
    · exact cutoffApprox_isTest _ (hG _ _)
    · exact isTest_heightCutoff _ _
    · exact isTest_heightCutoff _ _
  · intro f hf
    obtain ⟨n, hn⟩ := exists_slab_cutoff d f
    refine ⟨Encodable.encode (.inl n : ℕ ⊕ (ℕ × ℕ)), fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := happrox n f ε hε
    refine ⟨Encodable.encode (.inr (n,k) : ℕ ⊕ (ℕ × ℕ)), fun x => ?_⟩
    simp only [h, Encodable.encodek]
    have he : heightCutoff d (a n) x * f x = f x := by
      by_cases hs : x ∈ tsupport (f : BoxE d → ℝ)
      · rw [hn x hs, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]
    have hnon : 0 ≤ heightCutoff d (a n) x := (isTest_heightCutoff _ _).1 x
    change |f x - max (G n k x) 0 * heightCutoff d (a n) x| ≤ ε * heightCutoff d (a n) x
    by_cases hx : x ∈ slab d (a n)
    · have hh : |f x - max (G n k x) 0| ≤ |G n k x - f x| := by
        by_cases h0 : 0 ≤ G n k x
        · rw [max_eq_left h0, abs_sub_comm]
        · rw [max_eq_right (le_of_not_ge h0), sub_zero, abs_of_nonneg (hf x)]
          linarith [neg_le_abs (G n k x - f x)]
      calc
        _ = heightCutoff d (a n) x * |f x - max (G n k x) 0| := by
          rw [← abs_of_nonneg hnon, ← abs_mul, abs_of_nonneg hnon, mul_sub, he, mul_comm _ (max _ _)]
        _ ≤ _ := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (hh.trans (hk x hx).le) hnon
    · have hz : heightCutoff d (a n) x = 0 :=
        heightRamp_zero (le_of_not_ge (fun hh => hx ⟨mem_univ _, hh⟩))
      rw [hz, zero_mul] at he
      simp [hz, ← he]

theorem exists_vague_family (d : ℕ) : ∃ h : ℕ → Test d, MetrizesVague h := by
  obtain ⟨h, ht, he⟩ := exists_vague_embedding d
  exact ⟨h, metrizesVague_of_coordinates h ht he.injective he.isInducing⟩

theorem vagueCriterion : VagueCriterion :=
  vagueCriterion_of_family (fun d _ => exists_vague_family d)

/-- Lemma 3.1 using the coupling of Lemma 2.8 and the estimates of §4. -/
theorem lemma_3_1_of_inputs (coupling : Lemma28) (diagonal : DiagonalRate)
    (lattice : Equation5) : Lemma31 :=
  lemma31_of_comparison coupling (lemma_4_1_of_diagonal diagonal) lattice testEstimate vagueCriterion

theorem theorem22_of_lattice_coupling_diagonal (existsLaw : LatticeExistence)
    (lattice : Equation5) (coupling : Lemma28) (diagonal : DiagonalRate) : Theorem22 :=
  theorem22_of_remaining_inputs existsLaw lattice coupling diagonal vagueCriterion

end ZeroAverageGFF
