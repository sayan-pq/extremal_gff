module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Radon point measures and Poisson laws

We use these definitions on the cube or torus times (-∞, +∞]. On these locally
compact second-countable spaces, locally finite Borel measures are Radon.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped CompactlySupported ENNReal

namespace ZeroAverageGFF

def prob {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (A : Set Ω) : ℝ :=
  (P : Measure Ω).real A

/-- A locally finite countable sum of unit atoms. Repetitions give multiplicities. -/
structure PointMeasure (E : Type) [MeasurableSpace E] [TopologicalSpace E] where
  μ : Measure E
  locallyFinite : IsLocallyFiniteMeasure μ
  counting : ∃ (ι : Type) (_ : Countable ι) (x : ι → E), μ = Measure.sum (fun i => Measure.dirac (x i))

namespace PointMeasure

variable {E : Type} [MeasurableSpace E] [TopologicalSpace E]

def eval (ν : PointMeasure E) (f : C_c(E, ℝ)) : ℝ := ∫ x, f x ∂ν.μ

/-- Vague topology, the initial topology for integration against C_c(E, ℝ). -/
instance : TopologicalSpace (PointMeasure E) :=
  TopologicalSpace.induced (fun ν : PointMeasure E => ν.eval) inferInstance

instance : MeasurableSpace (PointMeasure E) := borel _
instance : BorelSpace (PointMeasure E) := ⟨rfl⟩

variable {ι : Type} [Fintype ι]

def atoms (x : ι → E) : PointMeasure E where
  μ := ∑ i, Measure.dirac (x i)
  locallyFinite := by infer_instance
  counting := ⟨ι, inferInstance, x, (Measure.sum_fintype _).symm⟩

@[simp]
theorem eval_atoms [MeasurableSingletonClass E] (x : ι → E) (f : C_c(E, ℝ)) :
    (atoms x).eval f = ∑ i, f (x i) := by
  change (∫ a, f a ∂(∑ i, Measure.dirac (x i))) = _
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

/-- A finite configuration varies continuously with its atoms, including at collisions. -/
theorem continuous_atoms [MeasurableSingletonClass E] :
    Continuous (atoms : (ι → E) → PointMeasure E) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  change Continuous (fun x : ι → E => (atoms x).eval f)
  simp only [eval_atoms]
  exact continuous_finsetSum _ fun i _ => f.continuous.comp (continuous_apply i)

end PointMeasure

/-- Joint count law on disjoint Borel sets of finite intensity. This specifies both
the Poisson marginals and their independence. The empty family is allowed. -/
def IsPoisson {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    (Λ : Measure E) (P : ProbabilityMeasure (PointMeasure E)) : Prop :=
  ∀ (k : ℕ) (A : Fin k → Set E), (∀ i, MeasurableSet (A i)) →
    (∀ i, Λ (A i) < ∞) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    ∀ m : Fin k → ℕ,
      prob P {ν | ∀ i, ν.μ (A i) = (m i : ℝ≥0∞)} =
        ∏ i, Real.exp (-(Λ.real (A i))) * Λ.real (A i) ^ m i / ((m i).factorial : ℝ)

/-- The map from ℝ includes only finite heights. The intensity gives no mass to +∞. -/
def heightIntensity : Measure (WithTop ℝ) :=
  (volume.withDensity (fun z : ℝ => ENNReal.ofReal (Real.exp (-z)))).map
    (fun z : ℝ => (z : WithTop ℝ))

end ZeroAverageGFF
