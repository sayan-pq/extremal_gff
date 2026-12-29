module

public import ZeroAverageGFF.Main
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # From a Poisson void probability to the Gumbel CDF -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace ZeroAverageGFF

variable {d : ℕ} {n : ℕ+}

def upperTail (d : ℕ) (z : ℝ) : Set (E d) := Set.univ ×ˢ Set.Ioi (z : WithTop ℝ)

def noExceedance (d : ℕ) (z : ℝ) : Set (PointMeasure (E d)) :=
  {ν | ν.μ (upperTail d z) = 0}

theorem measurableSet_upperTail (d : ℕ) (z : ℝ) : MeasurableSet (upperTail d z) :=
  MeasurableSet.univ.prod measurableSet_Ioi

/-- No atom strictly above z is precisely the weak inequality in (4). -/
theorem eta_preimage_noExceedance (z : ℝ) (ha : 0 < scale d n) :
    eta ⁻¹' noExceedance d z = maxAtMost d n (threshold d n z) := by
  ext ψ
  change (∑ x, Measure.dirac (position x, (mark d n (ψ x) : WithTop ℝ)))
    (upperTail d z) = 0 ↔ ∀ x, ψ x ≤ threshold d n z
  rw [sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)]
  simp only [Finset.mem_univ, forall_const, dirac_eq_zero_iff_notMem (measurableSet_upperTail d z)]
  simp [upperTail, mark, threshold, div_le_iff₀ ha, mul_comm z]

theorem heightIntensity_Ioi (z : ℝ) :
    heightIntensity (Set.Ioi (z : WithTop ℝ)) = ENNReal.ofReal (Real.exp (-z)) := by
  rw [heightIntensity, Measure.map_apply WithTop.measurable_coe measurableSet_Ioi,
    show (fun x : ℝ => (x : WithTop ℝ)) ⁻¹' Set.Ioi (z : WithTop ℝ) = Set.Ioi z from
      Set.ext fun _ => WithTop.coe_lt_coe,
    withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi z)
      (ae_of_all _ (fun x => (Real.exp_pos (-x)).le)),
    integral_exp_neg_Ioi]

theorem intensity_upperTail (d : ℕ) (z : ℝ) :
    intensity d (upperTail d z) = ENNReal.ofReal (Real.exp (-z)) := by
  have : SFinite heightIntensity := by unfold heightIntensity; infer_instance
  rw [intensity, upperTail, Measure.prod_prod, heightIntensity_Ioi]
  have h : (volume : Measure (Space d)) Set.univ = 1 := by
    change (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))) Set.univ = 1
    rw [Measure.pi_univ]
    simp [UnitAddCircle, AddCircle.measure_univ]
  rw [h, one_mul]

/-- Specialize the joint Poisson count law to one set and count zero. -/
theorem poisson_noExceedance {P : ProbabilityMeasure (PointMeasure (E d))}
    (hP : IsPoisson (intensity d) P) (z : ℝ) :
    prob P (noExceedance d z) = Real.exp (-Real.exp (-z)) := by
  have h := hP 1 (fun _ => upperTail d z) (fun _ => measurableSet_upperTail d z)
    (fun _ => by rw [intensity_upperTail]; exact ENNReal.ofReal_lt_top)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => 0)
  simpa [Fin.forall_fin_one, Fin.prod_univ_one, noExceedance, measureReal_def,
    intensity_upperTail, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

/-- An analytic obligation about the constants in (3). -/
def EventuallyPositiveScale : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ᶠ n : ℕ+ in atTop, 0 < scale d n

/-- The continuity-set step needed when applying weak convergence to a void event. -/
def VoidContinuity : Prop :=
  ∀ (d : ℕ) (z : ℝ), MeasurableSet (noExceedance d z) ∧
    ∀ (P : ℕ+ → ProbabilityMeasure (PointMeasure (E d))) (η : ProbabilityMeasure (PointMeasure (E d))),
      IsPoisson (intensity d) η → Tendsto P atTop (𝓝 η) →
      Tendsto (fun n => prob (P n) (noExceedance d z)) atTop (𝓝 (prob η (noExceedance d z)))

/-- Logical reduction, with both remaining side conditions explicit. -/
theorem corollary23_of_theorem22 (main : Theorem22) (pos : EventuallyPositiveScale)
    (void : VoidContinuity) : Corollary23 := by
  intro d hd P hP z
  obtain ⟨η, hη, hlim⟩ := main d hd P hP
  obtain ⟨hmeas, hvoid⟩ := void d z
  have h := hvoid (fun n => (P n).map eta) η hη hlim
  rw [poisson_noExceedance hη z] at h
  apply h.congr'
  filter_upwards [pos d hd] with n hn
  unfold prob
  simp only [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply continuous_eta.measurable hmeas, eta_preimage_noExceedance z hn]

end ZeroAverageGFF
