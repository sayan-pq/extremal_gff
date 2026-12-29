module
public import ZeroAverageGFF.VagueApproximation

/-! # Compactly supported Lipschitz cutoffs in the height variable -/

@[expose] public section
noncomputable section
open Set
open scoped Topology CompactlySupported

namespace ZeroAverageGFF

def heightClip (b : ℝ) (z : WithTop ℝ) : ℝ :=
  (min z (b : WithTop ℝ)).untopD b

@[simp] theorem heightClip_coe (b z : ℝ) : heightClip b z = min z b := by
  unfold heightClip
  rw [← WithTop.coe_min]
  rfl

@[simp] theorem heightClip_top (b : ℝ) : heightClip b ⊤ = b := by
  simp [heightClip]

theorem continuous_heightClip (b : ℝ) : Continuous (heightClip b) := by
  have hc : Continuous (fun z : WithTop ℝ => min z (b : WithTop ℝ)) :=
    continuous_id.min continuous_const
  apply (WithTop.continuousOn_untopD b).comp_continuous hc
  intro z
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_right z _)

def heightRamp (a : ℝ) (z : WithTop ℝ) : ℝ := max (heightClip (a + 1) z - a) 0

theorem heightRamp_zero {a : ℝ} {z : WithTop ℝ} (hz : z ≤ (a : WithTop ℝ)) :
    heightRamp a z = 0 := by
  obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hz)
  have hv := WithTop.coe_le_coe.mp hz
  simp only [heightRamp, heightClip_coe]
  exact max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans hv))

theorem heightRamp_one {a : ℝ} {z : WithTop ℝ} (hz : ((a + 1 : ℝ) : WithTop ℝ) ≤ z) :
    heightRamp a z = 1 := by
  rcases eq_or_ne z ⊤ with rfl | hn
  · simp [heightRamp]
  obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.mp hn
  simp [heightRamp, min_eq_right (WithTop.coe_le_coe.mp hz)]

theorem lipschitz_heightRamp (a : ℝ) : LipschitzWith 1 (fun z : ℝ => heightRamp a z) := by
  simp only [heightRamp, heightClip_coe]
  have hm : LipschitzWith 1 (fun z : ℝ => min z (a + 1)) := by
    simpa using LipschitzWith.id.min (LipschitzWith.const (a + 1))
  have hs : LipschitzWith 1 (fun z : ℝ => min z (a + 1) - a) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]
    exact hm.dist_le_mul x y
  simpa using hs.max (LipschitzWith.const 0)

def slab (d : ℕ) (a : ℝ) : Set (BoxE d) := univ ×ˢ Ici (a : WithTop ℝ)

theorem isCompact_slab (d : ℕ) (a : ℝ) : IsCompact (slab d a) := by
  unfold slab
  rw [← Icc_top]
  exact isCompact_univ.prod isCompact_Icc

def heightCutoff (d : ℕ) (a : ℝ) : Test d where
  toFun p := heightRamp a p.2
  continuous_toFun :=
    (((continuous_heightClip (a + 1)).sub continuous_const).max continuous_const).comp
      continuous_snd
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact (isCompact_slab d a)
    fun _p hp => ⟨mem_univ _, mem_Ici.mpr (le_of_not_ge (fun he => hp (heightRamp_zero he)))⟩

theorem isTest_heightCutoff (d : ℕ) (a : ℝ) : IsTest (heightCutoff d a) := by
  refine ⟨fun _ => le_max_right _ _, ⟨a, fun _ _ hz => heightRamp_zero (WithTop.coe_le_coe.mpr hz)⟩,
    ⟨1, zero_le_one, fun _ z w => ?_⟩⟩
  change |heightRamp a z - heightRamp a w| ≤ _
  simpa only [Real.dist_eq, NNReal.coe_one] using (lipschitz_heightRamp a).dist_le_mul z w


/-- Every compactly supported test is supported where one of the integer-height
cutoffs equals one. -/
theorem exists_slab_cutoff (d : ℕ) (f : Test d) :
    ∃ n : ℕ, ∀ p ∈ tsupport (f : BoxE d → ℝ), heightCutoff d (-(n : ℝ) - 1) p = 1 := by
  obtain ⟨v, hv⟩ := f.hasCompactSupport'.bddBelow_image (f := Prod.snd) continuous_snd.continuousOn
  obtain ⟨a, ha⟩ := exists_lt v
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  refine ⟨n, fun p hp => ?_⟩
  change heightRamp (-(n : ℝ) - 1) p.2 = 1
  apply heightRamp_one
  apply le_trans _ (hv (mem_image_of_mem Prod.snd hp))
  exact (WithTop.coe_le_coe.mpr (by linarith only [hn])).trans ha.le

end ZeroAverageGFF
