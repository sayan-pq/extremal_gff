module

public import ZeroAverageGFF.Model
public import ZeroAverageGFF.PointMeasures
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Reference statements for Theorem 2.2 and Corollary 2.3.
The challenge shares the nominal IsGFF and PointMeasure types and the
vague topology instance. The kernels, normalization, intensity, and
statement definitions below are frozen independently of the proof modules.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace GFFChallenge

open ZeroAverageGFF (IsGFF PointMeasure)

def prob {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (A : Set Ω) : ℝ :=
  (P : Measure Ω).real A

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Torus (d : ℕ) (n : ℕ+) := Fin d → ZMod n

variable {d : ℕ} {n : ℕ+}

/-- The representative in Vₙ = {0, …, n−1}ᵈ. -/
def liftSite (x : Torus d n) : Lattice d := fun i => (x i).val

/-- Average over the 2d oriented steps. This counts coincident neighbours with
multiplicity on the two smallest tori. -/
def step {R : Type} [AddGroup R] [One R] (f : (Fin d → R) → ℝ) (x : Fin d → R) : ℝ :=
  (∑ i : Fin d, (f (x + Pi.single i 1) + f (x - Pi.single i 1))) / (2 * (d : ℝ))

/-- Discrete k-step transition probabilities, obtained by iterating the Markov operator. -/
def transition {R : Type} [AddGroup R] [One R] [DecidableEq R]
    (k : ℕ) (x y : Fin d → R) : ℝ :=
  (step^[k]) (fun w => if w = y then 1 else 0) x

def latticeGreen (x y : Lattice d) : ℝ := ∑' k : ℕ, transition k x y

/-- The rate-one continuous-time walk has a Poisson(t) number of discrete steps. -/
def heatKernel (t : ℝ) (x y : Torus d n) : ℝ :=
  ∑' k : ℕ, Real.exp (-t) * t ^ k / (k.factorial : ℝ) * transition k x y

/-- Equation (1). Subtract the stationary mass before integrating. -/
def torusGreen (x y : Torus d n) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), heatKernel t x y - 1 / ((n : ℕ) : ℝ) ^ d

abbrev TorusLaws (d : ℕ) := (n : ℕ+) → ProbabilityMeasure (Torus d n → ℝ)
abbrev LatticeLaw (d : ℕ) := ProbabilityMeasure (Lattice d → ℝ)

def IsTorusGFF (P : TorusLaws d) : Prop := ∀ n, IsGFF torusGreen (P n)

def variance (d : ℕ) := latticeGreen (0 : Lattice d) 0

/-- Equation (3), N = nᵈ. Only the tail n → ∞ is used. -/
def centering (d : ℕ) (n : ℕ+) : ℝ :=
  let N : ℝ := ((n : ℕ) : ℝ) ^ d
  Real.sqrt (variance d) * (Real.sqrt (2 * Real.log N) -
    (Real.log (Real.log N) + Real.log (4 * Real.pi)) / (2 * Real.sqrt (2 * Real.log N)))

def scale (d : ℕ) (n : ℕ+) : ℝ := variance d / centering d n

def mark (d : ℕ) (n : ℕ+) (u : ℝ) : ℝ := (u - centering d n) / scale d n

def threshold (d : ℕ) (n : ℕ+) (z : ℝ) : ℝ := scale d n * z + centering d n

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

abbrev Space (d : ℕ) := Fin d → UnitAddCircle
abbrev E (d : ℕ) := Space d × WithTop ℝ

variable {d : ℕ} {n : ℕ+}

/-- Normalized Haar measure on (ℝ/ℤ)ᵈ times e⁻ᶻ dz. Each circle has length 1. -/
def intensity (d : ℕ) : Measure (E d) :=
  (volume : Measure (Space d)).prod heightIntensity

def position (x : Torus d n) : Space d :=
  fun i => (((x i).val : ℝ) / ((n : ℕ) : ℝ) : ℝ)

/-- Equation (2), as a function of the field configuration. -/
def eta (ψ : Torus d n → ℝ) : PointMeasure (E d) :=
  PointMeasure.atoms (fun x => (position x, (mark d n (ψ x) : WithTop ℝ)))

/-- Theorem 2.2. Weak convergence of laws for the vague topology on Mₚ(E). -/
def Theorem22 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ P : TorusLaws d, IsTorusGFF P →
    ∃ η : ProbabilityMeasure (PointMeasure (E d)),
      IsPoisson (intensity d) η ∧
      Tendsto (fun n => (P n).map eta) atTop (𝓝 η)

/-- The maximum is at most u iff every site is at most u. -/
def maxAtMost (d : ℕ) (n : ℕ+) (u : ℝ) : Set (Torus d n → ℝ) :=
  {ψ | ∀ x, ψ x ≤ u}

/-- Corollary 2.3, equation (4). The standard Gumbel CDF at every real z. -/
def Corollary23 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ P : TorusLaws d, IsTorusGFF P → ∀ z : ℝ,
    Tendsto (fun n => prob (P n) (maxAtMost d n (threshold d n z)))
      atTop (𝓝 (Real.exp (-Real.exp (-z))))

end GFFChallenge
