module
public import ZeroAverageGFF.FinitePoissonProcess
public import Mathlib.Probability.Independence.InfinitePi

/-! # Local assembly of finite samples on height slabs -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology CompactlySupported ENNReal NNReal

namespace ZeroAverageGFF

/-- The top slab contains (+∞). Lower slabs use half-open unit intervals. -/
def poissonSlab (d : ℕ) : ℕ → Set (BoxE d)
  | 0 => univ ×ˢ Ioi (0 : WithTop ℝ)
  | n+1 => univ ×ˢ Ioc ((-((n : ℝ)+1) : ℝ) : WithTop ℝ) ((-(n : ℝ) : ℝ) : WithTop ℝ)

theorem measurableSet_poissonSlab (d n : ℕ) : MeasurableSet (poissonSlab d n) := by
  cases n
  · exact MeasurableSet.univ.prod measurableSet_Ioi
  · exact MeasurableSet.univ.prod measurableSet_Ioc

theorem poissonSlab_height_le {d n : ℕ} {x : BoxE d} (hx : x ∈ poissonSlab d (n+1)) :
    x.2 ≤ ((-(n : ℝ) : ℝ) : WithTop ℝ) := hx.2.2

/-- A sample records its size together with the positions in its slab. -/
abbrev SlabSample (d n : ℕ) := Σ k : ℕ, Fin k → poissonSlab d n

abbrev SlabSamples (d : ℕ) := ∀ n : ℕ, SlabSample d n

def slabAtoms {d n : ℕ} (s : SlabSample d n) : BoxProcess d :=
  PointMeasure.atoms (fun i => (s.2 i : BoxE d))

theorem slabAtoms_apply_eq_zero {d n : ℕ} (s : SlabSample d n) {U : Set (BoxE d)}
    (hm : MeasurableSet U) (hd : Disjoint (poissonSlab d n) U) : (slabAtoms s).μ U = 0 := by
  change (∑ i : Fin s.1, Measure.dirac (s.2 i : BoxE d)) U = 0
  rw [← Measure.sum_fintype, Measure.sum_apply _ hm, tsum_fintype]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.dirac_apply' _ hm]
  exact indicator_of_notMem (fun hi => Set.disjoint_left.mp hd (s.2 i).2 hi) _

theorem disjoint_poissonSlab_upper {d N n : ℕ} (hn : N < n) :
    Disjoint (poissonSlab d n) ((univ : Set (Cube d)) ×ˢ
      Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  refine Set.disjoint_left.mpr fun x hx hy => (mem_Ioi.mp hy.2).not_ge ?_
  exact (poissonSlab_height_le hx).trans
    (WithTop.coe_le_coe.mpr (neg_le_neg (Nat.cast_le.mpr (Nat.le_of_lt_succ hn))))

theorem slabSample_sum_locallyFinite {d : ℕ} (s : SlabSamples d) :
    IsLocallyFiniteMeasure (Measure.sum fun n => (slabAtoms (s n)).μ) := by
  constructor
  intro x
  obtain ⟨a,ha⟩ := exists_lt x.2
  obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
  obtain ⟨N,hN⟩ := exists_nat_gt (-b)
  let U := (univ : Set (Cube d)) ×ˢ Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ)
  have hm : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioi
  have hx : x ∈ U := ⟨mem_univ _, (WithTop.coe_lt_coe.mpr (by linarith)).trans ha⟩
  refine ⟨U, (isOpen_univ.prod isOpen_Ioi).mem_nhds hx, ?_⟩
  rw [Measure.sum_apply _ hm, tsum_eq_sum (s := Finset.range (N+1))]
  · apply ENNReal.sum_lt_top.mpr
    intro n _
    have : IsFiniteMeasure (slabAtoms (s n)).μ := by unfold slabAtoms PointMeasure.atoms; infer_instance
    exact measure_lt_top _ _
  · intro n hn
    exact slabAtoms_apply_eq_zero (s n) hm (disjoint_poissonSlab_upper (by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn))

/-- Summing one finite sample per slab gives a locally finite point measure. -/
def assembleSlabSamples {d : ℕ} (s : SlabSamples d) : BoxProcess d where
  μ := Measure.sum fun n => (slabAtoms (s n)).μ
  locallyFinite := slabSample_sum_locallyFinite s
  counting := ⟨Σ n : ℕ, Fin (s n).1, inferInstance, fun i => (s i.1).2 i.2, by
    ext A hA
    simp only [Measure.sum_apply _ hA, slabAtoms, PointMeasure.atoms, ← Measure.sum_fintype]
    exact (tsum_sigma _).symm⟩

theorem slabAtoms_measurable {d n : ℕ} : Measurable (slabAtoms (d := d) (n := n)) := by
  rw [measurable_iff_comap_le]
  apply le_iInf
  intro k
  apply MeasurableSpace.comap_le_iff_le_map.mpr
  rw [MeasurableSpace.map_comp]
  apply Measurable.le_map
  change Measurable (PointMeasure.atoms ∘ (fun x : Fin k → poissonSlab d n =>
    fun i => (x i : BoxE d)))
  exact PointMeasure.continuous_atoms.measurable.comp
    (Measurable.of_eval fun i => measurable_subtypeVal.comp (measurable_pi_apply i))

theorem assembleSlabSamples_eval {d : ℕ} (s : SlabSamples d) (f : Test d)
    {N : ℕ} (hzero : ∀ x : BoxE d, x.2 ≤ ((-(N : ℝ) : ℝ) : WithTop ℝ) → f x = 0) :
    (assembleSlabSamples s).eval f = ∑ n ∈ Finset.range (N+1), (slabAtoms (s n)).eval f := by
  have := (assembleSlabSamples s).locallyFinite
  have hi : Integrable f (assembleSlabSamples s).μ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport'
  change Integrable f (Measure.sum fun n => (slabAtoms (s n)).μ) at hi
  unfold PointMeasure.eval
  change (∫ x, f x ∂Measure.sum (fun n => (slabAtoms (s n)).μ)) = _
  rw [integral_sum_measure hi]
  apply tsum_eq_sum
  intro n hn
  change (slabAtoms (s n)).eval f = 0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
    intro he; subst n; simp at hn)
  have hNj : N ≤ j := by simpa using hn
  rw [slabAtoms, PointMeasure.eval_atoms]
  apply Finset.sum_eq_zero
  intro i _
  exact hzero _ ((poissonSlab_height_le ((s (j+1)).2 i).2).trans
    (WithTop.coe_le_coe.mpr (neg_le_neg (Nat.cast_le.mpr hNj))))

theorem assembleSlabSamples_measurable {d : ℕ} :
    Measurable (assembleSlabSamples (d := d)) := by
  obtain ⟨h,_,he⟩ := exists_vague_embedding d
  rw [measurable_iff_comap_le]
  change (borel (BoxProcess d)).comap _ ≤ _
  rw [he.isInducing.eq_induced, borel_comap, MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  rw [← BorelSpace.measurable_eq (α := ℕ → ℝ)]
  apply Measurable.of_eval
  intro i
  obtain ⟨z,hz⟩ := test_zero_below_height (h i)
  obtain ⟨N,hN⟩ := exists_nat_gt (-z)
  have hzero (x : BoxE d) (hx : x.2 ≤ ((-(N : ℝ) : ℝ) : WithTop ℝ)) :
      h i x = 0 := hz x (hx.trans (WithTop.coe_le_coe.mpr (by linarith)))
  change Measurable (fun s : SlabSamples d => (assembleSlabSamples s).eval (h i))
  simp_rw [assembleSlabSamples_eval _ _ hzero]
  exact Finset.measurable_sum _ fun n _ => (PointMeasure.continuous_eval (h i)).measurable.comp
    (slabAtoms_measurable.comp (measurable_pi_apply n))

theorem boxIntensity_poissonSlab_lt_top (d n : ℕ) :
    boxIntensity d (poissonSlab d n) < ⊤ := by
  have : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  let U := (univ : Set (Cube d)) ×ˢ Ioi ((-(n : ℝ) : ℝ) : WithTop ℝ)
  have hsub : poissonSlab d n ⊆ U := by
    cases n with
    | zero => simp [U, poissonSlab]
    | succ j =>
      intro x hx
      have hx' : ((-((j : ℝ)+1) : ℝ) : WithTop ℝ) < x.2 := hx.2.1
      simpa [U] using (show x ∈ (univ : Set (Cube d)) ×ˢ
        Ioi ((-((j : ℝ)+1) : ℝ) : WithTop ℝ) from ⟨mem_univ _,hx'⟩)
  refine (measure_mono hsub).trans_lt ?_
  dsimp only [U]
  rw [boxIntensity, Measure.prod_prod, measure_univ, one_mul, heightIntensity_Ioi]
  exact ENNReal.ofReal_lt_top

instance (d n : ℕ) : Nonempty (poissonSlab d n) := by
  let x : Cube d := fun _ => ⟨0, le_rfl, zero_le_one⟩
  cases n with
  | zero =>
    exact ⟨⟨(x,⊤), mem_univ _, WithTop.coe_lt_top _⟩⟩
  | succ j =>
    refine ⟨⟨(x, (-(j : ℝ) : ℝ)), mem_univ _, ?_⟩⟩
    change ((-((j : ℝ)+1) : ℝ) : WithTop ℝ) < ((-(j : ℝ) : ℝ) : WithTop ℝ) ∧
      ((-(j : ℝ) : ℝ) : WithTop ℝ) ≤ ((-(j : ℝ) : ℝ) : WithTop ℝ)
    exact ⟨WithTop.coe_lt_coe.mpr (by linarith), le_rfl⟩

/-- Restriction of the intensity, viewed as a finite measure on the slab subtype. -/
def slabIntensity (d n : ℕ) : FiniteMeasure (poissonSlab d n) :=
  ⟨(boxIntensity d).comap Subtype.val, ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ h => (measurableSet_poissonSlab d n).subtype_image h) _ MeasurableSet.univ,
      image_univ, Subtype.range_val]
    exact boxIntensity_poissonSlab_lt_top d n⟩⟩

theorem measurable_slabSample_mk (d n k : ℕ) :
    Measurable (@Sigma.mk ℕ (fun j => Fin j → poissonSlab d n) k) :=
  Measurable.of_le_map (iInf_le _ k)

/-- Sample the Poisson count and then the corresponding independent slab positions. -/
def slabSampleLaw (d n : ℕ) : ProbabilityMeasure (SlabSample d n) :=
  let Λ := slabIntensity d n
  let μ := Measure.sum fun k : ℕ => poissonMeasure Λ.mass {k} •
    (Measure.pi fun _ : Fin k => Λ.normalize.toMeasure).map (Sigma.mk k)
  have : IsProbabilityMeasure μ := ⟨by
    change Measure.sum _ univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.map_apply (measurable_slabSample_mk d n _)
      MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
    rw [← measure_iUnion (fun i j hij => Set.disjoint_singleton.mpr hij)
      (fun _ => measurableSet_singleton _)]
    have hu : (⋃ k : ℕ, ({k} : Set ℕ)) = univ := by ext k; simp
    rw [hu, measure_univ]⟩
  μ.toProbabilityMeasure

/-- One independent sample from each slab defines the candidate box law. -/
def boxPoissonLaw (d : ℕ) : ProbabilityMeasure (BoxProcess d) :=
  (Measure.infinitePi fun n => (slabSampleLaw d n).toMeasure).toProbabilityMeasure.map
    assembleSlabSamples

theorem biUnion_poissonSlab_range (d N : ℕ) :
    (⋃ n ∈ Finset.range (N+1), poissonSlab d n) =
      (univ : Set (Cube d)) ×ˢ Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ) := by
  induction N with
  | zero => simp [poissonSlab]
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ih]
    ext x
    have hb : ((-((N : ℝ)+1) : ℝ) : WithTop ℝ) ≤ ((-(N : ℝ) : ℝ) : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr (by linarith)
    simp only [poissonSlab, mem_union, mem_prod, mem_univ, true_and, mem_Ioc, mem_Ioi,
      Nat.cast_succ]
    exact ⟨fun h => h.elim And.left (hb.trans_lt ·), fun h =>
      (le_or_gt x.2 ((-(N : ℝ) : ℝ) : WithTop ℝ)).elim (fun h' => Or.inl ⟨h,h'⟩) Or.inr⟩

theorem poissonSlab_disjoint (d : ℕ) : Pairwise (fun i j => Disjoint (poissonSlab d i) (poissonSlab d j)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  have hi : poissonSlab d i ⊆ (univ : Set (Cube d)) ×ˢ Ioi ((-(i : ℝ) : ℝ) : WithTop ℝ) := by
    rw [← biUnion_poissonSlab_range]
    exact subset_iUnion_of_subset i (subset_iUnion_of_subset (Finset.mem_range.mpr (Nat.lt_succ_self i)) Subset.rfl)
  exact (disjoint_poissonSlab_upper hlt).symm.mono_left hi

theorem iUnion_poissonSlab (d : ℕ) : (⋃ n, poissonSlab d n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨a,ha⟩ := exists_lt x.2
  obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ha)
  obtain ⟨N,hN⟩ := exists_nat_gt (-b)
  have hx : x ∈ (univ : Set (Cube d)) ×ˢ Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ) :=
    ⟨mem_univ _, (WithTop.coe_lt_coe.mpr (by linarith)).trans ha⟩
  rw [← biUnion_poissonSlab_range] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,(mem_iUnion.mp hi).2⟩

theorem slabIntensity_map (d n : ℕ) :
    (slabIntensity d n).toMeasure.map Subtype.val = (boxIntensity d).restrict (poissonSlab d n) := by
  ext A hA
  rw [Measure.map_apply measurable_subtypeVal hA, Measure.restrict_apply hA]
  change (boxIntensity d).comap Subtype.val (Subtype.val ⁻¹' A) = _
  rw [Measure.comap_preimage _ _ Subtype.val_injective measurable_subtypeVal
    (fun _ h => ((measurableSet_poissonSlab d n).subtype_image h).nullMeasurableSet) hA,
    Subtype.range_val]

theorem boxIntensity_eq_sum_slabs (d : ℕ) :
    boxIntensity d = Measure.sum (fun n => (boxIntensity d).restrict (poissonSlab d n)) := by
  ext A hA
  rw [Measure.sum_apply _ hA]
  simp_rw [Measure.restrict_apply hA]
  have hmeas n : MeasurableSet (A ∩ poissonSlab d n) := hA.inter (measurableSet_poissonSlab d n)
  have hdisj : Pairwise (fun i j => Disjoint (A ∩ poissonSlab d i) (A ∩ poissonSlab d j)) :=
    fun _ _ hij => (poissonSlab_disjoint d hij).mono inter_subset_right inter_subset_right
  rw [← measure_iUnion hdisj hmeas, ← inter_iUnion, iUnion_poissonSlab, inter_univ]

end ZeroAverageGFF
