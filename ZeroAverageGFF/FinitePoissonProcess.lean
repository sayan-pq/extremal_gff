module
public import ZeroAverageGFF.LaplaceWeak
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Integration

/-! # Finite Poisson point-process laws -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped CompactlySupported ENNReal NNReal

namespace ZeroAverageGFF

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [MeasurableSingletonClass X]

/-- The law of a fixed number of independent points with common distribution `Q`. -/
def iidPointLaw (Q : ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure (PointMeasure X) :=
  ((Measure.pi (fun _ : Fin n => Q.toMeasure)).toProbabilityMeasure).map PointMeasure.atoms

/-- Mix the fixed-size samples using the Poisson distribution for their size. -/
def finitePoissonProcess (Q : ProbabilityMeasure X) (r : ℝ≥0) :
    ProbabilityMeasure (PointMeasure X) :=
  let μ := Measure.sum (fun n : ℕ =>
    poissonMeasure r {n} • (iidPointLaw Q n).toMeasure)
  have : IsProbabilityMeasure μ := ⟨by
    change Measure.sum _ univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← measure_iUnion (fun i j hij => Set.disjoint_singleton.mpr hij)
      (fun _ => measurableSet_singleton _)]
    have hu : (⋃ n : ℕ, ({n} : Set ℕ)) = univ := by ext n; simp
    rw [hu, measure_univ]⟩
  μ.toProbabilityMeasure

/-- A multiplicative statistic on a fixed-size independent sample has
expectation equal to a power of its one-point expectation. -/
theorem iidPointLaw_integral_of_product (Q : ProbabilityMeasure X) (n : ℕ)
    (g : PointMeasure X → ℝ) (hg : Measurable g) (a : X → ℝ)
    (hprod : ∀ x : Fin n → X, g (PointMeasure.atoms x) = ∏ i, a (x i)) :
    (∫ ν, g ν ∂(iidPointLaw Q n).toMeasure) = (∫ x, a x ∂Q.toMeasure)^n := by
  rw [iidPointLaw, ProbabilityMeasure.toMeasure_map,
    integral_map PointMeasure.continuous_atoms.measurable.aemeasurable
      hg.aestronglyMeasurable]
  change (∫ x : Fin n → X, g (PointMeasure.atoms x)
    ∂Measure.pi (fun _ : Fin n => Q.toMeasure)) = _
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) x => a x)]
  simp

theorem iidPointLaw_laplace (Q : ProbabilityMeasure X) (n : ℕ)
    (f : C_c(X, ℝ)) :
    (∫ ν, Real.exp (-ν.eval f) ∂(iidPointLaw Q n).toMeasure) =
      (∫ x, Real.exp (-f x) ∂Q.toMeasure)^n := by
  refine iidPointLaw_integral_of_product Q n _ ?_ _ fun x => ?_
  · exact (Real.continuous_exp.comp (PointMeasure.continuous_eval f).neg).measurable
  · simp only [PointMeasure.eval_atoms, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- The generating function of the Poisson weights. -/
theorem poisson_power_series (r : ℝ≥0) (a : ℝ) :
    (∑' n : ℕ, (poissonMeasure r).real {n} * a^n) = Real.exp ((r : ℝ)*(a-1)) := by
  simp_rw [poissonMeasure_real_singleton]
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ)*a)).mul_left
    (Real.exp (-(r : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at hs
  have hpow (n : ℕ) : Real.exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial : ℝ) * a^n =
      Real.exp (-(r : ℝ)) * (((r : ℝ)*a)^n / (n.factorial : ℝ)) := by
    rw [mul_pow]
    ring
  change (∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial : ℝ) * a^n) = _
  simp_rw [hpow]
  convert hs.tsum_eq using 1
  congr 1
  ring
omit [BorelSpace X] [SecondCountableTopology X] [MeasurableSingletonClass X] in
/-- A geometric sequence of fixed-size expectations sums to the
Poisson exponential when the sample size has Poisson law. -/
theorem finitePoissonProcess_integral_of_power (Q : ProbabilityMeasure X) (r : ℝ≥0)
    (g : PointMeasure X → ℝ) (hg : Integrable g (finitePoissonProcess Q r).toMeasure)
    (a : ℝ) (ha : ∀ n : ℕ, (∫ ν, g ν ∂(iidPointLaw Q n).toMeasure) = a^n) :
    (∫ ν, g ν ∂(finitePoissonProcess Q r).toMeasure) = Real.exp ((r : ℝ)*(a-1)) := by
  change Integrable g (Measure.sum fun n : ℕ => poissonMeasure r {n} •
    (iidPointLaw Q n).toMeasure) at hg
  change (∫ ν, g ν ∂(Measure.sum fun n : ℕ => poissonMeasure r {n} •
    (iidPointLaw Q n).toMeasure)) = _
  rw [integral_sum_measure hg]
  simp_rw [integral_smul_measure, smul_eq_mul, ← measureReal_def, ha]
  exact poisson_power_series r a

/-- Averaging the fixed-size Laplace expression over the Poisson count
gives the exponential of the intensity integral. -/
theorem finitePoissonProcess_laplace (Q : ProbabilityMeasure X) (r : ℝ≥0)
    (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    (∫ ν, Real.exp (-ν.eval f) ∂(finitePoissonProcess Q r).toMeasure) =
      Real.exp ((r : ℝ)*((∫ x, Real.exp (-f x) ∂Q.toMeasure)-1)) := by
  refine finitePoissonProcess_integral_of_power Q r _ ?_ _ (fun n => iidPointLaw_laplace Q n f)
  exact integrable_exp_neg_of_nonneg (PointMeasure.continuous_eval f).measurable
    (fun ν => integral_nonneg hf)

/-- With normalization by the total intensity, the exponent is the
integral against the prescribed finite intensity measure. -/
theorem finitePoissonProcess_laplace_intensity [Nonempty X] (Λ : FiniteMeasure X)
    (f : C_c(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    (∫ ν, Real.exp (-ν.eval f) ∂(finitePoissonProcess Λ.normalize Λ.mass).toMeasure) =
      Real.exp (-(∫ x, (1-Real.exp (-f x)) ∂(Λ : Measure X))) := by
  rw [finitePoissonProcess_laplace _ _ _ hf]
  have hi : Integrable (fun x => Real.exp (-f x)) Λ.normalize.toMeasure :=
    integrable_exp_neg_of_nonneg (show Measurable (fun x => f x) from f.continuous.measurable) hf
  have he : (Λ : Measure X) = (Λ.mass : ℝ≥0∞) • Λ.normalize.toMeasure :=
    congrArg (fun μ : FiniteMeasure X => (μ : Measure X)) Λ.self_eq_mass_smul_normalize
  rw [he, integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal,
    integral_sub (integrable_const (1 : ℝ)) hi, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  congr 1
  ring

end ZeroAverageGFF
