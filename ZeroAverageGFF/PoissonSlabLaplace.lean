module
public import ZeroAverageGFF.PoissonSlabs

/-! # Laplace functional of the independent slab construction -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology CompactlySupported ENNReal NNReal

namespace ZeroAverageGFF

/-- A multiplicative statistic of the sampled positions has the Poisson
generating-function expectation on one slab. -/
theorem slabSampleLaw_integral_of_product (d n : ℕ)
    (g : SlabSample d n → ℝ) (hg : Measurable g)
    (hi : Integrable g (slabSampleLaw d n).toMeasure)
    (a : poissonSlab d n → ℝ)
    (ha : ∀ (k : ℕ) (x : Fin k → poissonSlab d n), g ⟨k,x⟩ = ∏ i, a (x i)) :
    (∫ s, g s ∂(slabSampleLaw d n).toMeasure) =
      Real.exp (((slabIntensity d n).mass : ℝ) *
        ((∫ x, a x ∂(slabIntensity d n).normalize.toMeasure)-1)) := by
  let Λ := slabIntensity d n
  let Q := Λ.normalize.toMeasure
  let μ (k : ℕ) := (Measure.pi fun _ : Fin k => Q).map
    (@Sigma.mk ℕ (fun j => Fin j → poissonSlab d n) k)
  change Integrable g (Measure.sum fun k : ℕ => poissonMeasure Λ.mass {k} • μ k) at hi
  change (∫ s, g s ∂(Measure.sum fun k : ℕ => poissonMeasure Λ.mass {k} • μ k)) = _
  rw [integral_sum_measure hi]
  have he (k : ℕ) : (∫ s, g s ∂μ k) = (∫ x, a x ∂Q)^k := by
    rw [integral_map (measurable_slabSample_mk d n k).aemeasurable hg.aestronglyMeasurable]
    simp_rw [ha]
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin k) x => a x)]
    simp
  simp_rw [integral_smul_measure, smul_eq_mul, ← measureReal_def, he]
  exact poisson_power_series _ _

theorem slabSample_laplace (d n : ℕ) (f : Test d) (hf : ∀ x, 0 ≤ f x) :
    (∫ s, Real.exp (-(slabAtoms s).eval f) ∂(slabSampleLaw d n).toMeasure) =
      Real.exp (-(∫ x in poissonSlab d n, (1-Real.exp (-f x)) ∂boxIntensity d)) := by
  let Λ := slabIntensity d n
  let g (s : SlabSample d n) := Real.exp (-(slabAtoms s).eval f)
  let a (x : poissonSlab d n) := Real.exp (-f x)
  have hm : Measurable (fun s : SlabSample d n => (slabAtoms s).eval f) :=
    (PointMeasure.continuous_eval f).measurable.comp slabAtoms_measurable
  have hg : Measurable g := Real.continuous_exp.measurable.comp hm.neg
  have hi : Integrable g (slabSampleLaw d n).toMeasure :=
    integrable_exp_neg_of_nonneg hm (fun _ => integral_nonneg hf)
  have ha (k : ℕ) (x : Fin k → poissonSlab d n) : g ⟨k,x⟩ = ∏ i, a (x i) := by
    dsimp [g, a, slabAtoms]
    simp only [PointMeasure.eval_atoms, ← Finset.sum_neg_distrib, Real.exp_sum]
  change (∫ s, g s ∂(slabSampleLaw d n).toMeasure) = _
  rw [slabSampleLaw_integral_of_product d n g hg hi a ha, ← slabIntensity_map]
  have hm' : Measurable (fun x : poissonSlab d n => f x) :=
    f.continuous.measurable.comp measurable_subtypeVal
  have ha' : Integrable a Λ.normalize.toMeasure :=
    integrable_exp_neg_of_nonneg hm' (fun x => hf x)
  have he : Λ.toMeasure = (Λ.mass : ℝ≥0∞) • Λ.normalize.toMeasure :=
    congrArg (fun μ : FiniteMeasure (poissonSlab d n) => μ.toMeasure) Λ.self_eq_mass_smul_normalize
  have hb : AEStronglyMeasurable (fun x : BoxE d => 1-Real.exp (-f x))
      (Λ.toMeasure.map Subtype.val) :=
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      (show Measurable (fun x : BoxE d => f x) from f.continuous.measurable).neg)).aestronglyMeasurable
  rw [integral_map measurable_subtypeVal.aemeasurable hb]
  change Real.exp ((Λ.mass : ℝ)*((∫ x, a x ∂Λ.normalize.toMeasure)-1)) =
    Real.exp (-(∫ x, (1-a x) ∂Λ.toMeasure))
  rw [he, integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal,
    integral_sub (integrable_const _) ha', integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  congr 1
  ring

/-- The expectation of a product over finitely many slabs factors. -/
theorem integral_slabSamples_prod {d : ℕ} (N : ℕ)
    (g : (n : ℕ) → SlabSample d n → ℝ) (hg : ∀ n, Measurable (g n)) :
    (∫ s, ∏ n ∈ Finset.range (N+1), g n (s n)
      ∂Measure.infinitePi (fun n => (slabSampleLaw d n).toMeasure)) =
      ∏ n ∈ Finset.range (N+1), ∫ s, g n s ∂(slabSampleLaw d n).toMeasure := by
  let μ := Measure.infinitePi fun n => (slabSampleLaw d n).toMeasure
  change (∫ s, ∏ n ∈ Finset.range (N+1), g n (s n) ∂μ) = _
  let I := ↥(Finset.range (N+1))
  have hind : iIndepFun (fun n s => g n (s n)) μ := iIndepFun_infinitePi hg
  have hprod := (hind.precomp (show Function.Injective (Subtype.val : I → ℕ) from
    Subtype.val_injective)).integral_fun_prod_eq_prod_integral fun n : I =>
      ((hg n).comp (measurable_pi_apply n.1)).aestronglyMeasurable
  change (∫ s, ∏ n : I, g n (s n) ∂μ) = ∏ n : I, ∫ s, g n (s n) ∂μ at hprod
  have hleft (s : SlabSamples d) :
      (∏ n : I, g n (s n)) = ∏ n ∈ Finset.range (N+1), g n (s n) :=
    Finset.prod_coe_sort (Finset.range (N+1)) (f := fun n => g n (s n))
  rw [← integral_congr_ae (Eventually.of_forall hleft), hprod,
    Finset.prod_coe_sort (Finset.range (N+1)) (f := fun n => ∫ s, g n (s n) ∂μ)]
  apply Finset.prod_congr rfl
  intro n _
  rw [← integral_map (measurable_pi_apply n).aemeasurable (hg n).aestronglyMeasurable]
  rw [Measure.infinitePi_map_eval]

private theorem boxPoissonLaw_laplace_prefix {d : ℕ} (f : Test d) (hf : ∀ x, 0 ≤ f x)
    {N : ℕ} (hzero : ∀ x : BoxE d, x.2 ≤ ((-(N : ℝ) : ℝ) : WithTop ℝ) → f x = 0) :
    (∫ ν, Real.exp (-ν.eval f) ∂(boxPoissonLaw d).toMeasure) =
      ∏ n ∈ Finset.range (N+1),
        Real.exp (-(∫ x in poissonSlab d n, (1-Real.exp (-f x)) ∂boxIntensity d)) := by
  let μ := Measure.infinitePi fun n => (slabSampleLaw d n).toMeasure
  let g (n : ℕ) (s : SlabSample d n) := Real.exp (-(slabAtoms s).eval f)
  have hg (n : ℕ) : Measurable (g n) :=
    (Real.continuous_exp.measurable.comp (PointMeasure.continuous_eval f).measurable.neg).comp
      slabAtoms_measurable
  have hν : Measurable (fun ν : BoxProcess d => Real.exp (-ν.eval f)) :=
    Real.continuous_exp.measurable.comp (PointMeasure.continuous_eval f).measurable.neg
  rw [boxPoissonLaw, ProbabilityMeasure.toMeasure_map,
    integral_map assembleSlabSamples_measurable.aemeasurable hν.aestronglyMeasurable]
  change (∫ s, Real.exp (-(assembleSlabSamples s).eval f) ∂μ) = _
  simp_rw [assembleSlabSamples_eval _ _ hzero, ← Finset.sum_neg_distrib, Real.exp_sum]
  change (∫ s, ∏ n ∈ Finset.range (N+1), g n (s n) ∂μ) = _
  rw [integral_slabSamples_prod N g hg]
  apply Finset.prod_congr rfl
  intro n _
  exact slabSample_laplace d n f hf

/-- The assembled law has the Poisson Laplace functional on compactly
supported nonnegative tests. -/
theorem boxPoissonLaw_laplace {d : ℕ} (f : Test d) (hf : ∀ x, 0 ≤ f x) :
    (∫ ν, Real.exp (-ν.eval f) ∂(boxPoissonLaw d).toMeasure) =
      Real.exp (-(∫ x, (1-Real.exp (-f x)) ∂boxIntensity d)) := by
  obtain ⟨z,hz⟩ := test_zero_below_height f
  obtain ⟨N,hN⟩ := exists_nat_gt (-z)
  let U := (univ : Set (Cube d)) ×ˢ Ioi ((-(N : ℝ) : ℝ) : WithTop ℝ)
  let a (x : BoxE d) := 1-Real.exp (-f x)
  have hzero (x : BoxE d) (hx : x.2 ≤ ((-(N : ℝ) : ℝ) : WithTop ℝ)) :
      f x = 0 := hz x (hx.trans (WithTop.coe_le_coe.mpr (by linarith)))
  have hm : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Ioi
  have hmeas : Measurable a := measurable_const.sub (Real.continuous_exp.measurable.comp
    (show Measurable (fun x => f x) from f.continuous.measurable).neg)
  have hi (n : ℕ) : IntegrableOn a (poissonSlab d n) (boxIntensity d) := by
    apply (integrableOn_const (C := (1 : ℝ)) (boxIntensity_poissonSlab_lt_top d n).ne).mono'
      hmeas.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    unfold a
    rw [Real.norm_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x))))]
    exact sub_le_self _ (Real.exp_pos _).le
  have he : U.indicator a = a := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hh : x.2 ≤ ((-(N : ℝ) : ℝ) : WithTop ℝ) :=
        le_of_not_gt fun h => hx ⟨mem_univ _,h⟩
      simp [a, hzero x hh]
  rw [boxPoissonLaw_laplace_prefix f hf hzero, ← Real.exp_sum, Finset.sum_neg_distrib]
  change Real.exp (-(∑ n ∈ Finset.range (N+1), ∫ x in poissonSlab d n, a x ∂boxIntensity d)) = _
  rw [← integral_biUnion_finset _ (fun n _ => measurableSet_poissonSlab d n)
    (fun _ _ _ _ hij => poissonSlab_disjoint d hij) (fun n _ => hi n),
    biUnion_poissonSlab_range]
  change Real.exp (-(∫ x in U, a x ∂boxIntensity d)) = Real.exp (-(∫ x, a x ∂boxIntensity d))
  rw [← integral_indicator hm, he]

theorem lattice_tendsto_boxPoissonLaw {d : ℕ} (hd : 3 ≤ d)
    {P : LatticeLaw d} (hP : IsGFF latticeGreen P) :
    Tendsto (fun n => P.map (zeta n)) atTop (𝓝 (boxPoissonLaw d)) :=
  lattice_box_limit_of_poisson_laplace hd hP boxPoissonLaw_laplace

end ZeroAverageGFF
