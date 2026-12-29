module
public import ZeroAverageGFF.PartitionLaplace

/-! # Finite rectangle meshes for compactly supported Laplace tests -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace ZeroAverageGFF

/-- Adjacent cells use the same endpoint, so every grid boundary belongs
to one cell. The index is allowed to be zero to include the cube face. -/
def meshInterval (h : ℝ) (j : ℤ) : Set ℝ :=
  Ioc ((j - 1 : ℤ) * h) ((j : ℝ) * h)

theorem meshInterval_disjoint {h : ℝ} (hh : 0 ≤ h) :
    Pairwise (fun i j => Disjoint (meshInterval h i) (meshInterval h j)) := by
  intro i j hij
  wlog horder : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt horder) hij.symm)).symm
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hc : ((i : ℤ) : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by
    exact_mod_cast (show i ≤ j-1 by omega)
  exact hy.1.not_ge (hx.2.trans (mul_le_mul_of_nonneg_right hc hh))

theorem mem_meshInterval_ceil {h : ℝ} (hh : 0 < h) (x : ℝ) :
    x ∈ meshInterval h ⌈x/h⌉ := by
  constructor
  · apply (lt_div_iff₀ hh).mp
    push_cast
    have hc := Int.ceil_lt_add_one (x/h)
    linarith only [hc]
  · exact (div_le_iff₀ hh).mp (Int.le_ceil (x/h))

theorem abs_sub_le_of_mem_meshInterval {h x y : ℝ} {j : ℤ}
    (hx : x ∈ meshInterval h j) (hy : y ∈ meshInterval h j) : |x-y| ≤ h := by
  have hx₁ := hx.1
  have hx₂ := hx.2
  have hy₁ := hy.1
  have hy₂ := hy.2
  simp only [Int.cast_sub, Int.cast_one, sub_mul, one_mul] at hx₁ hy₁
  exact abs_le.mpr ⟨by linarith only [hx₁,hy₂], by linarith only [hx₂,hy₁]⟩

/-- The spatial mesh covers the entire closed cube, including its faces. -/
def cubeMesh (d : ℕ) (h : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc 0 ⌈1/h⌉

def cubeMeshCell {d : ℕ} (h : ℝ) (j : Fin d → ℤ) : Set (Cube d) :=
  cubeRectangle (fun i => (↑(j i - 1 : ℤ) : ℝ) * h) (fun i => (j i : ℝ)*h)

theorem mem_cubeMeshCell_ceil {d : ℕ} {h : ℝ} (hh : 0 < h) (x : Cube d) :
    let j (i : Fin d) := ⌈(x i : ℝ)/h⌉
    j ∈ cubeMesh d h ∧ x ∈ cubeMeshCell h j := by
  dsimp only
  constructor
  · rw [cubeMesh, Fintype.mem_piFinset]
    intro i
    refine Finset.mem_Icc.mpr ⟨?_, Int.ceil_mono (div_le_div_of_nonneg_right (x i).2.2 hh.le)⟩
    exact Int.ceil_nonneg (div_nonneg (x i).2.1 hh.le)
  · intro i _
    exact mem_meshInterval_ceil hh (x i)

theorem cubeMeshCell_disjoint {d : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    Pairwise (fun i j => Disjoint (cubeMeshCell (d := d) h i) (cubeMeshCell h j)) := by
  classical
  intro i j hij
  obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
    by_contra! hc
    exact hij (funext hc)
  exact Set.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp (meshInterval_disjoint hh hk)
      (hx k (mem_univ k)) (hy k (mem_univ k))

/-- Height bins start just above the selected lower cutoff. The final
bin extends all the way to the compactification point. -/
def heightMeshLower (z h : ℝ) (j : ℕ) : ℝ := z + j*h

def heightMeshUpper (z h : ℝ) (N j : ℕ) : WithTop ℝ :=
  if j < N then (heightMeshLower z h (j+1) : WithTop ℝ) else ⊤

def heightMeshCell (z h : ℝ) (N j : ℕ) : Set (WithTop ℝ) :=
  Ioc (heightMeshLower z h j : WithTop ℝ) (heightMeshUpper z h N j)

theorem heightMeshCell_disjoint {z h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    (Iic N : Set ℕ).PairwiseDisjoint (heightMeshCell z h N) := by
  intro i hi j hj hij
  wlog horder : i < j generalizing i j
  · exact (this hj hi hij.symm (lt_of_le_of_ne (le_of_not_gt horder) hij.symm)).symm
  have hiN : i < N := horder.trans_le hj
  have hab : heightMeshLower z h (i+1) ≤ heightMeshLower z h j := by
    unfold heightMeshLower
    gcongr
    omega
  refine Set.disjoint_left.mpr fun x hx hy => hy.1.not_ge (hx.2.trans ?_)
  simpa [heightMeshUpper, hiN] using WithTop.coe_le_coe.mpr hab

theorem exists_mem_heightMeshCell {z h : ℝ} (hh : 0 < h) (N : ℕ)
    {x : WithTop ℝ} (hx : (z : WithTop ℝ) < x) :
    ∃ j ≤ N, x ∈ heightMeshCell z h N j := by
  by_cases htail : (heightMeshLower z h N : WithTop ℝ) < x
  · exact ⟨N, le_rfl, htail, by simp [heightMeshUpper]⟩
  have hxN := le_of_not_gt htail
  lift x to ℝ using ne_top_of_le_ne_top WithTop.coe_ne_top hxN
  rw [WithTop.coe_lt_coe] at hx
  rw [WithTop.coe_le_coe] at hxN
  have hi := mem_meshInterval_ceil hh (x-z)
  let k := ⌈(x-z)/h⌉
  have hk₀ : 0 < k := Int.ceil_pos.mpr (div_pos (sub_pos.mpr hx) hh)
  have hkN : k ≤ (N : ℤ) := by
    apply Int.ceil_le.mpr
    apply (div_le_iff₀ hh).mpr
    simpa [heightMeshLower, sub_le_iff_le_add', add_comm] using hxN
  let j := (k-1).toNat
  have hj : (j : ℤ) = k-1 := Int.toNat_of_nonneg (by omega)
  have hjN : j < N := by omega
  refine ⟨j, hjN.le, ?_⟩
  change (heightMeshLower z h j : WithTop ℝ) < (x : WithTop ℝ) ∧
    (x : WithTop ℝ) ≤ heightMeshUpper z h N j
  rw [heightMeshUpper, ite_eq_left hjN, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  have hj' : (j : ℝ) = ((k-1 : ℤ) : ℝ) := by exact_mod_cast hj
  have hi₁ : ((k-1 : ℤ) : ℝ)*h < x-z := hi.1
  have hi₂ : x-z ≤ (k : ℝ)*h := hi.2
  unfold heightMeshLower
  constructor
  · rw [hj']
    linarith only [hi₁]
  · rw [Nat.cast_add, Nat.cast_one, hj']
    push_cast
    linarith only [hi₂]

def rectangleMesh (d : ℕ) (h : ℝ) (N : ℕ) : Finset ((Fin d → ℤ) × ℕ) :=
  (cubeMesh d h).product (Finset.range (N+1))

def rectangleMeshCell {d : ℕ} (z h k : ℝ) (N : ℕ) (j : (Fin d → ℤ) × ℕ) :
    Set (BoxE d) :=
  cubeMeshCell h j.1 ×ˢ heightMeshCell z k N j.2

theorem rectangleMeshCell_disjoint {d : ℕ} {z h k : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (N : ℕ) :
    (rectangleMesh d h N : Set ((Fin d → ℤ) × ℕ)).PairwiseDisjoint
      (rectangleMeshCell z h k N) := by
  intro i hi j hj hij
  have hbound (l) (hl : l ∈ rectangleMesh d h N) : l.2 ≤ N := by
    have hr := (Finset.mem_product.mp hl).2
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  by_cases hsp : i.1 = j.1
  · have hht : i.2 ≠ j.2 := fun he => hij (Prod.ext hsp he)
    exact Set.disjoint_left.mp (heightMeshCell_disjoint hk N
      (hbound i hi) (hbound j hj) hht) hx.2 hy.2
  · exact Set.disjoint_left.mp (cubeMeshCell_disjoint hh hsp) hx.1 hy.1

theorem iUnion_rectangleMeshCell {d : ℕ} {z h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (N : ℕ) :
    (⋃ j ∈ rectangleMesh d h N, rectangleMeshCell z h k N j) =
      (univ : Set (Cube d)) ×ˢ Ioi (z : WithTop ℝ) := by
  ext x
  simp only [mem_iUnion, mem_prod, mem_univ, true_and, mem_Ioi]
  constructor
  · rintro ⟨j, _, hx⟩
    have hj : z ≤ heightMeshLower z k j.2 := by
      unfold heightMeshLower
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hk.le)
    exact (WithTop.coe_le_coe.mpr hj).trans_lt hx.2.1
  · intro hx
    obtain ⟨j, hj, hjx⟩ := exists_mem_heightMeshCell hk N hx
    obtain ⟨hi, hix⟩ := mem_cubeMeshCell_ceil hh x.1
    exact ⟨(_, j), Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩,
      hix, hjx⟩

theorem measurableSet_rectangleMeshCell {d : ℕ} (z h k : ℝ) (N : ℕ)
    (j : (Fin d → ℤ) × ℕ) :
    MeasurableSet (rectangleMeshCell z h k N j) :=
  (measurableSet_cubeRectangle _ _).prod measurableSet_Ioc

theorem rectangleMesh_total_intensity {d : ℕ} {z h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (N : ℕ) :
    (∑ j ∈ rectangleMesh d h N, (boxIntensity d).real (rectangleMeshCell z h k N j)) =
      Real.exp (-z) := by
  classical
  have : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  let U := (univ : Set (Cube d)) ×ˢ Ioi (z : WithTop ℝ)
  have hU : boxIntensity d U ≠ ⊤ := by
    dsimp only [U]
    rw [boxIntensity, Measure.prod_prod, measure_univ, one_mul, heightIntensity_Ioi]
    exact ENNReal.ofReal_ne_top
  have hsubset j (hj : j ∈ rectangleMesh d h N) : rectangleMeshCell z h k N j ⊆ U := by
    intro x hx
    dsimp only [U]
    rw [← iUnion_rectangleMeshCell hh hk N]
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hx⟩⟩
  rw [← measureReal_biUnion_finset (rectangleMeshCell_disjoint hh.le hk.le N)
    (fun j _ => measurableSet_rectangleMeshCell z h k N j)
    (fun j hj => ne_top_of_le_ne_top hU (measure_mono (hsubset j hj))),
    iUnion_rectangleMeshCell hh hk N]
  rw [Measure.real, boxIntensity, Measure.prod_prod, measure_univ, one_mul, heightIntensity_Ioi,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem heightMeshLower_le_upper (z k : ℝ) (hk : 0 ≤ k) (N j : ℕ) :
    (heightMeshLower z k j : WithTop ℝ) ≤ heightMeshUpper z k N j := by
  unfold heightMeshUpper
  split_ifs
  · apply WithTop.coe_le_coe.mpr
    unfold heightMeshLower
    gcongr
    omega
  · exact le_top

theorem rectangleMesh_cell_intensity_le {d : ℕ} {z h k : ℝ}
    (hk : 0 ≤ k) (N : ℕ) (j : (Fin d → ℤ) × ℕ) :
    (boxIntensity d).real (rectangleMeshCell z h k N j) ≤
      if j.2 < N then Real.exp (-z)*k else Real.exp (-(heightMeshLower z k N)) := by
  have : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  rw [rectangleMeshCell, boxIntensity, measureReal_prod_prod]
  have hsp : (volume : Measure (Cube d)).real (cubeMeshCell h j.1) ≤ 1 := by
    convert (measureReal_mono (μ := (volume : Measure (Cube d)))
      (subset_univ (cubeMeshCell h j.1))) using 1; simp
  apply (mul_le_of_le_one_left measureReal_nonneg hsp).trans
  let a := heightMeshLower z k j.2
  have haz : z ≤ a := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hk)
  unfold heightMeshCell heightMeshUpper
  split_ifs with hj
  · let b := heightMeshLower z k (j.2+1)
    have hb : b = a+k := by simp [b, a, heightMeshLower, add_mul, add_assoc]
    have hab : a ≤ b := by rw [hb]; exact le_add_of_nonneg_right hk
    change heightIntensity.real (Ioc (a : WithTop ℝ) (b : WithTop ℝ)) ≤ _
    rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi (WithTop.coe_le_coe.mpr hab))
      measurableSet_Ioi (by rw [heightIntensity_Ioi]; exact ENNReal.ofReal_ne_top)]
    simp only [Measure.real, heightIntensity_Ioi, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have he : Real.exp (-b) = Real.exp (-a)*Real.exp (-k) := by
      rw [hb, neg_add, Real.exp_add]
    rw [he, ← mul_one_sub]
    calc
      Real.exp (-a)*(1-Real.exp (-k)) ≤ Real.exp (-a)*k :=
        mul_le_mul_of_nonneg_left (by linarith only [Real.one_sub_le_exp_neg k])
          (Real.exp_pos _).le
      _ ≤ Real.exp (-z)*k :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg haz)) hk
  · rw [Ioc_top, Measure.real, heightIntensity_Ioi, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have hc : (N : ℝ) ≤ j.2 := by exact_mod_cast (le_of_not_gt hj)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hc hk) z

/-- The tail cell can start beyond any prescribed real height. -/
theorem exists_rectangleMesh_small_intensity {d : ℕ} (z h T : ℝ)
    {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ k : ℝ, 0 < k ∧ k ≤ ρ ∧ ∃ N : ℕ, T ≤ heightMeshLower z k N ∧
      heightMeshLower z k N ≤ max z (max T (-Real.log δ)) + ρ ∧
      ∀ j : (Fin d → ℤ) × ℕ,
        (boxIntensity d).real (rectangleMeshCell z h k N j) ≤ δ := by
  let k := min ρ (δ / Real.exp (-z))
  have hk : 0 < k := lt_min hρ (div_pos hδ (Real.exp_pos _))
  let B := max z (max T (-Real.log δ))
  let q := (B-z)/k
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (le_max_left ..)) hk.le
  let N := ⌈q⌉.toNat
  have hN : (N : ℝ) = (⌈q⌉ : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hq)
  have hb : B ≤ heightMeshLower z k N := by
    have h := (div_le_iff₀ hk).mp (show q ≤ (N : ℝ) by rw [hN]; exact Int.le_ceil q)
    unfold heightMeshLower
    linarith only [h]
  have hb' : heightMeshLower z k N ≤ B + ρ := by
    have h := Int.ceil_lt_add_one q
    rw [← hN] at h
    have h' := (lt_div_iff₀ hk).mp (show (N : ℝ)-1 < (B-z)/k by
      dsimp [q] at h
      linarith only [h])
    unfold heightMeshLower
    linarith only [h', min_le_left ρ (δ / Real.exp (-z))]
  have hBT := (le_max_left T (-Real.log δ)).trans (le_max_right z _)
  refine ⟨k, hk, min_le_left .., N, hBT.trans hb, hb', fun j => ?_⟩
  apply (rectangleMesh_cell_intensity_le hk.le N j).trans
  split_ifs
  · have h := (le_div_iff₀ (Real.exp_pos (-z))).mp
      (show k ≤ δ / Real.exp (-z) from min_le_right ..)
    rwa [mul_comm] at h
  · rw [← Real.exp_log hδ]
    apply Real.exp_le_exp.mpr
    have h := ((le_max_right T (-Real.log δ)).trans (le_max_right z _)).trans hb
    linarith only [h]

/-- Continuity at infinity holds uniformly over the spatial cube. -/
theorem continuous_height_tail_uniform {d : ℕ} {f : BoxE d → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ (x : Cube d) (v : WithTop ℝ), (T : WithTop ℝ) < v →
      |f (x,v) - f (x,⊤)| < ε := by
  let U : Set (BoxE d) := {p | |f p - f (p.1,⊤)| < ε}
  have hU : IsOpen U := isOpen_lt
    (hf.sub (hf.comp (continuous_fst.prodMk continuous_const))).abs continuous_const
  have hsub : (univ : Set (Cube d)) ×ˢ {⊤} ⊆ U := by
    rintro ⟨x,v⟩ ⟨_, hv⟩
    have he : v = ⊤ := hv
    simpa [U, he] using hε
  obtain ⟨u,v,_,hv,hu,hvt,hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hsub
  obtain ⟨T,hT,hTv⟩ := nhds_top_basis.mem_iff.mp (hv.mem_nhds (hvt rfl))
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp hT.ne
  exact ⟨t, fun x w hw => hprod ⟨hu (mem_univ x), hTv hw⟩⟩

theorem dist_le_of_mem_cubeMeshCell {d : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {j : Fin d → ℤ} {x y : Cube d} (hx : x ∈ cubeMeshCell h j)
    (hy : y ∈ cubeMeshCell h j) : dist x y ≤ h := by
  apply (dist_pi_le_iff hh).mpr
  intro i
  change dist (x i : ℝ) (y i : ℝ) ≤ h
  rw [Real.dist_eq]
  exact abs_sub_le_of_mem_meshInterval (hx i (mem_univ i)) (hy i (mem_univ i))

/-- A single mesh makes both the intensity of every cell and the
oscillation of a continuous test on every cell arbitrarily small. -/
theorem exists_rectangleMesh_small_oscillation {d : ℕ} {f : BoxE d → ℝ}
    (hf : Continuous f) (z : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ h k : ℝ, 0 < h ∧ 0 < k ∧ ∃ N : ℕ,
      ∀ j ∈ rectangleMesh d h N,
        (boxIntensity d).real (rectangleMeshCell z h k N j) ≤ δ ∧
        ∀ x ∈ rectangleMeshCell z h k N j, ∀ y ∈ rectangleMeshCell z h k N j,
          |f x-f y| ≤ ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨T,hT⟩ := continuous_height_tail_uniform hf he
  let B := max z (max T (-Real.log δ))
  let K := (univ : Set (Cube d)) ×ˢ Icc z (B+1)
  let g (p : Cube d × ℝ) := f (p.1, (p.2 : WithTop ℝ))
  have hg : Continuous g := hf.comp
    (continuous_fst.prodMk (WithTop.continuous_coe.comp continuous_snd))
  obtain ⟨r,hr,hrg⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ.prod isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous
      hg.continuousOn) ε hε
  have htop_cont : Continuous (fun x : Cube d => f (x,⊤)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  obtain ⟨s,hs,hsf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous htop_cont) (ε/3) he
  let h := min (r/2) (s/2)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  let ρ := min 1 (r/2)
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  obtain ⟨k,hk,hkρ,N,hNT,hNB,hmass⟩ :=
    exists_rectangleMesh_small_intensity (d := d) z h T hδ hρ
  refine ⟨h,k,hh,hk,N, fun j _ => ⟨hmass j, ?_⟩⟩
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy
  have hxy := dist_le_of_mem_cubeMeshCell hh.le hx.1 hy.1
  by_cases hj : j.2 < N
  · have htop (w : WithTop ℝ) (hw : w ∈ heightMeshCell z k N j.2) :
        w ≤ (heightMeshLower z k (j.2+1) : WithTop ℝ) := by
      simpa [heightMeshUpper, hj] using hw.2
    lift u to ℝ using ne_top_of_le_ne_top WithTop.coe_ne_top (htop u hx.2)
    lift v to ℝ using ne_top_of_le_ne_top WithTop.coe_ne_top (htop v hy.2)
    have hhigh : heightMeshLower z k (j.2+1) ≤ B+1 := by
      refine le_trans ?_ (hNB.trans (add_le_add_right (show ρ ≤ 1 from min_le_left ..) B))
      unfold heightMeshLower
      gcongr
      omega
    have hlow : z ≤ heightMeshLower z k j.2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hk.le)
    have hK {w : ℝ} (hw : (w : WithTop ℝ) ∈ heightMeshCell z k N j.2) :
        w ∈ Icc z (B+1) :=
      ⟨hlow.trans (WithTop.coe_lt_coe.mp hw.1).le,
        (WithTop.coe_le_coe.mp (htop _ hw)).trans hhigh⟩
    have huv : dist u v ≤ k := by
      have endpoints {w : ℝ} (hw : (w : WithTop ℝ) ∈ heightMeshCell z k N j.2) :
          heightMeshLower z k j.2 < w ∧ w ≤ heightMeshLower z k (j.2+1) :=
        ⟨WithTop.coe_lt_coe.mp hw.1, WithTop.coe_le_coe.mp (htop _ hw)⟩
      have hu := endpoints hx.2
      have hv := endpoints hy.2
      have hab : heightMeshLower z k (j.2+1) = heightMeshLower z k j.2+k := by
        simp [heightMeshLower, add_mul, add_assoc]
      rw [hab] at hu hv
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
    have hd : dist (x,u) (y,v) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(hxy.trans (min_le_left ..)).trans_lt (by linarith),
        (huv.trans (hkρ.trans (min_le_right ..))).trans_lt (by linarith)⟩
    have h := hrg (x,u) (show (x,u) ∈ K from ⟨mem_univ _,hK hx.2⟩)
      (y,v) (show (y,v) ∈ K from ⟨mem_univ _,hK hy.2⟩) hd
    rw [Real.dist_eq] at h
    exact h.le
  · have hjN : N ≤ j.2 := le_of_not_gt hj
    have hjT : T ≤ heightMeshLower z k j.2 := by
      apply hNT.trans
      unfold heightMeshLower
      gcongr
    have hx' := hT x u ((WithTop.coe_le_coe.mpr hjT).trans_lt hx.2.1)
    have hy' := hT y v ((WithTop.coe_le_coe.mpr hjT).trans_lt hy.2.1)
    have htop := hsf ((hxy.trans (min_le_right ..)).trans_lt (by linarith))
    rw [Real.dist_eq] at htop
    calc
      _ ≤ |f (x,u)-f (x,⊤)| + |f (x,⊤)-f (y,v)| := abs_sub_le ..
      _ ≤ |f (x,u)-f (x,⊤)| + (|f (x,⊤)-f (y,⊤)| + |f (y,⊤)-f (y,v)|) :=
        add_le_add_right (abs_sub_le ..) _
      _ ≤ ε := by rw [abs_sub_comm (f (y,⊤))]; linarith only [hx',hy',htop]

end ZeroAverageGFF
