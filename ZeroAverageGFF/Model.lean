module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Simple random walk and the Gaussian laws

Das and Hazra, arXiv:1808.03500v1, §2. The side length is positive. Probability laws
live on the coordinate spaces themselves, so the sample space may vary with n.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace ZeroAverageGFF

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

/-- Definition 2.1, also used for the infinite-volume field. The Gaussian condition
is joint over every finite subset. Since the means vanish, the second moments
are the covariances. -/
structure IsGFF {S : Type} (G : S → S → ℝ) (P : ProbabilityMeasure (S → ℝ)) : Prop where
  gaussian : IsGaussianProcess (fun x ω => ω x) (P : Measure (S → ℝ))
  centered : ∀ x : S, (∫ ω, ω x ∂(P : Measure (S → ℝ))) = 0
  covariance : ∀ x y : S, (∫ ω, ω x * ω y ∂(P : Measure (S → ℝ))) = G x y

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

end ZeroAverageGFF
