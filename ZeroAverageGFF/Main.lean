module

public import ZeroAverageGFF.Model
public import ZeroAverageGFF.PointMeasures
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The main statements of Das and Hazra, §2.1

These are named propositions. They do not add assumptions to the Lean environment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace ZeroAverageGFF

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

theorem continuous_eta : Continuous (eta (d := d) (n := n)) := by
  apply PointMeasure.continuous_atoms.comp
  exact continuous_pi fun x => continuous_const.prodMk
    (WithTop.continuous_coe.comp (((continuous_apply x).sub continuous_const).div_const _))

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

end ZeroAverageGFF
