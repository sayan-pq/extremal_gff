module
public import ZeroAverageGFF.MillsRatio

/-! # Spatial grid density in the lattice first-moment calculation -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology

namespace ZeroAverageGFF
variable {d : ℕ}

def cubeRectangle (a b : Fin d → ℝ) : Set (Cube d) :=
  Set.pi Set.univ fun i => {x : unitInterval | (x : ℝ) ∈ Set.Ioc (a i) (b i)}

theorem measurableSet_cubeRectangle (a b : Fin d → ℝ) :
    MeasurableSet (cubeRectangle a b) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurable_subtypeVal measurableSet_Ioc

private def coordinateGridSites (n : ℕ+) (a b : ℝ) : Finset (ZMod n) :=
  Finset.univ.filter fun x => (x.val : ℝ) / ((n : ℕ) : ℝ) ∈ Set.Ioc a b

private def gridLower (n : ℕ+) (a : ℝ) : ℤ := max (-1) ⌊a*((n : ℕ) : ℝ)⌋
private def gridUpper (n : ℕ+) (b : ℝ) : ℤ := min (((n : ℕ) : ℤ)-1) ⌊b*((n : ℕ) : ℝ)⌋

private theorem coordinateGridSites_card (n : ℕ+) (a b : ℝ) :
    (coordinateGridSites n a b).card = (gridUpper n b - gridLower n a).toNat := by
  let I := Finset.Ioc (gridLower n a) (gridUpper n b)
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hm (y : ℤ) : y ∈ I ↔
      0 ≤ y ∧ y < ((n : ℕ) : ℤ) ∧ (y : ℝ)/((n : ℕ) : ℝ) ∈ Set.Ioc a b := by
    simp only [I, Finset.mem_Ioc, gridLower, gridUpper, max_lt_iff, le_min_iff,
      Int.floor_lt, Int.le_floor, Set.mem_Ioc, lt_div_iff₀ hn, div_le_iff₀ hn]
    constructor
    · rintro ⟨⟨h₀, ha⟩, ⟨h₁, hb⟩⟩
      exact ⟨by omega, by omega, ha, hb⟩
    · rintro ⟨h₀, h₁, ha, hb⟩
      exact ⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩
  have he : I.image (fun y : ℤ => (y : ZMod n)) = coordinateGridSites n a b := by
    ext x
    simp only [Finset.mem_image, coordinateGridSites, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h0, h1, h2⟩ := (hm y).mp hy
      have hv : ((y : ZMod n).val : ℤ) = y :=
        (ZMod.val_intCast _).trans (Int.emod_eq_of_lt h0 h1)
      have hv' : ((y : ZMod n).val : ℝ) = (y : ℝ) := by exact_mod_cast hv
      rwa [hv']
    · intro hx
      refine ⟨x.val, (hm _).mpr ⟨by positivity, by exact_mod_cast x.val_lt, ?_⟩, ?_⟩
      · simpa only [Int.cast_natCast] using hx
      · simp
  rw [← he, Finset.card_image_of_injOn, Int.card_Ioc]
  intro x hx y hy hxy
  obtain ⟨hx₀, hx₁, _⟩ := (hm x).mp hx
  obtain ⟨hy₀, hy₁, _⟩ := (hm y).mp hy
  have hv := congrArg (fun z : ZMod n => (z.val : ℤ)) hxy
  simpa only [ZMod.val_intCast, Int.emod_eq_of_lt hx₀ hx₁, Int.emod_eq_of_lt hy₀ hy₁] using hv

private theorem tendsto_floor_scaled (a : ℝ) :
    Tendsto (fun n : ℕ+ => (⌊a*((n : ℕ) : ℝ)⌋ : ℝ) / ((n : ℕ) : ℝ)) atTop (𝓝 a) := by
  have hinv := tendsto_inv_atTop_zero.comp tendsto_side
  have hl := (tendsto_const_nhds (x := a)).sub hinv
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards with n
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    change a - ((n : ℕ) : ℝ)⁻¹ ≤ (⌊a*((n : ℕ) : ℝ)⌋ : ℝ) / ((n : ℕ) : ℝ)
    rw [le_div_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards with n
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    exact (div_le_iff₀ hn).mpr (Int.floor_le _)

private theorem coordinateGrid_density (a b : ℝ) :
    Tendsto (fun n : ℕ+ => ((coordinateGridSites n a b).card : ℝ) / ((n : ℕ) : ℝ))
      atTop (𝓝 (max (min 1 b - max 0 a) 0)) := by
  have hinv := tendsto_inv_atTop_zero.comp tendsto_side
  have hneg := hinv.const_mul (-1 : ℝ)
  have hone := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  simp only [mul_zero, sub_zero] at hneg hone
  have h := ((hone.min (tendsto_floor_scaled b)).sub
    (hneg.max (tendsto_floor_scaled a))).max (tendsto_const_nhds (x := (0 : ℝ)))
  apply h.congr'
  filter_upwards with n
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  let r : ℝ := (n : ℕ)
  change max (min (1-r⁻¹) (((⌊b*r⌋ : ℤ) : ℝ)/r) -
    max ((-1 : ℝ)*r⁻¹) (((⌊a*r⌋ : ℤ) : ℝ)/r)) 0 = _
  rw [coordinateGridSites_card, ← Int.cast_natCast, Int.toNat_eq_max]
  simp only [Int.cast_max, Int.cast_zero, Int.cast_sub, gridUpper, gridLower,
    Int.cast_min, Int.cast_natCast, Int.cast_one, Int.cast_neg]
  rw [← max_div_div_right hn.le, zero_div, sub_div,
    ← min_div_div_right hn.le, ← max_div_div_right hn.le,
    sub_div, div_self hn.ne', one_div, div_eq_mul_inv (-1 : ℝ)]

private theorem unitInterval_volume_clipped (a b : ℝ) :
    (volume : Measure unitInterval).real {x | (x : ℝ) ∈ Set.Ioc a b} =
      max (min 1 b - max 0 a) 0 := by
  unfold Measure.real
  rw [unitInterval.volume_apply]
  have he : Subtype.val '' ({x : unitInterval | (x : ℝ) ∈ Set.Ioc a b}) =
      Set.Icc (0 : ℝ) 1 ∩ Set.Ioc a b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x,hx⟩, hy, rfl⟩
  rw [he, measure_congr (t := Set.Ioc (max 0 a) (min 1 b)) ?_]
  · exact Real.volume_real_Ioc
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
    change (0 ≤ x ∧ x ≤ 1) ∧ (a < x ∧ x ≤ b) ↔ max 0 a < x ∧ x ≤ min 1 b
    rw [max_lt_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩
      exact ⟨⟨lt_of_le_of_ne h₀ (Ne.symm hx), h₂⟩,⟨h₁,h₃⟩⟩
    · rintro ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩
      exact ⟨⟨h₀.le,h₂⟩,⟨h₁,h₃⟩⟩

/-- The fraction of the regular grid in a rectangle tends to its volume,
including rectangles clipped by the boundary of the cube. -/
theorem cubeRectangle_grid_density (a b : Fin d → ℝ) :
    Tendsto (fun n : ℕ+ => ((cubeGridSites n (cubeRectangle a b)).card : ℝ)/((n : ℕ) : ℝ)^d)
      atTop (𝓝 ((volume : Measure (Cube d)).real (cubeRectangle a b))) := by
  classical
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin d)) fun i _ =>
    coordinateGrid_density (a i) (b i)
  have hv : (volume : Measure (Cube d)).real (cubeRectangle a b) =
      ∏ i, max (min 1 (b i) - max 0 (a i)) 0 := by
    rw [Measure.real, cubeRectangle, volume_pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => unitInterval_volume_clipped (a i) (b i)
  rw [hv]
  apply h.congr'
  filter_upwards with n
  have he : cubeGridSites n (cubeRectangle a b) =
      Fintype.piFinset (fun i => coordinateGridSites n (a i) (b i)) := by
    ext x
    simp [cubeGridSites, cubeRectangle, Fintype.mem_piFinset, coordinateGridSites, cubePosition]
  rw [he, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib]
  simp

/-- The expected count in a clipped spatial rectangle and a finite height
interval converges to the product of volume and height intensity. -/
theorem lattice_box_firstMoment_limit (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (a b : Fin d → ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun n : ℕ+ =>
      ∫ ω, (zeta n ω).μ.real (cubeRectangle a b ×ˢ Ioc (s : WithTop ℝ) (t : WithTop ℝ))
        ∂P.toMeasure) atTop
      (𝓝 ((boxIntensity d).real (cubeRectangle a b ×ˢ Ioc (s : WithTop ℝ) (t : WithTop ℝ)))) := by
  have hst' : (s : WithTop ℝ) ≤ (t : WithTop ℝ) := by exact_mod_cast hst
  have htail : heightIntensity.real (Ioc (s : WithTop ℝ) (t : WithTop ℝ)) =
      Real.exp (-s) - Real.exp (-t) := by
    rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi hst') measurableSet_Ioi
      (by rw [heightIntensity_Ioi]; exact ENNReal.ofReal_ne_top)]
    simp [Measure.real, heightIntensity_Ioi, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  rw [boxIntensity, measureReal_prod_prod, htail]
  exact lattice_rectangle_firstMoment_limit hd hP (measurableSet_cubeRectangle a b) hst
    (cubeRectangle_grid_density a b)

/-- The same first-moment limit for a height interval extending to +∞. -/
theorem lattice_box_upperTail_firstMoment_limit (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) (a b : Fin d → ℝ) (s : ℝ) :
    Tendsto (fun n : ℕ+ =>
      ∫ ω, (zeta n ω).μ.real (cubeRectangle a b ×ˢ Ioi (s : WithTop ℝ)) ∂P.toMeasure)
      atTop (𝓝 ((boxIntensity d).real (cubeRectangle a b ×ˢ Ioi (s : WithTop ℝ)))) := by
  have : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  rw [boxIntensity, measureReal_prod_prod, show heightIntensity.real (Ioi (s : WithTop ℝ)) = Real.exp (-s) by
    rw [Measure.real, heightIntensity_Ioi, ENNReal.toReal_ofReal (Real.exp_pos _).le]]
  apply ((cubeRectangle_grid_density a b).mul
    (lattice_site_exceedance_limit hd hP (fun _ => 0) s)).congr'
  filter_upwards [eventuallyPositiveScale d hd] with n hn
  rw [lattice_spatial_height_firstMoment hP (measurableSet_cubeRectangle a b) measurableSet_Ioi]
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ)^d := by positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hN.ne']
  congr 2
  ext ω
  change threshold d n s < ω 0 ↔ (s : WithTop ℝ) < (mark d n (ω 0) : WithTop ℝ)
  rw [WithTop.coe_lt_coe, mark, lt_div_iff₀ hn, lt_sub_iff_add_lt, threshold, mul_comm s]

/-- The first-moment condition for the rectangles used in the
Kallenberg criterion, allowing +∞ as the upper endpoint. -/
theorem lattice_box_firstMoment (hd : 3 ≤ d) {P : LatticeLaw d}
    (hP : IsGFF latticeGreen P) (a b : Fin d → ℝ) (s : ℝ)
    (t : WithTop ℝ) (hst : (s : WithTop ℝ) ≤ t) :
    Tendsto (fun n : ℕ+ =>
      ∫ ω, (zeta n ω).μ.real (cubeRectangle a b ×ˢ Ioc (s : WithTop ℝ) t) ∂P.toMeasure)
      atTop (𝓝 ((boxIntensity d).real (cubeRectangle a b ×ˢ Ioc (s : WithTop ℝ) t))) := by
  induction t using WithTop.recTopCoe with
  | top => simpa only [Set.Ioc_top] using lattice_box_upperTail_firstMoment_limit hd hP a b s
  | coe t => exact lattice_box_firstMoment_limit hd hP a b (WithTop.coe_le_coe.mp hst)

end ZeroAverageGFF
