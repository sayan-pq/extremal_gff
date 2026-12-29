module

public import ZeroAverageGFF.Model

/-!
# Green function inputs (§2.2) and the diagonal estimate (§4.1)

The two decay bounds are stated off the diagonal, where the negative powers of
distance make sense. We write the powers as reciprocals since d ≥ 3.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace ZeroAverageGFF

section Exit
variable {d : ℕ} {R : Type} [AddGroup R] [One R]

/-- The transition operator stopped just before leaving V. -/
def killedStep (V : Set (Fin d → R)) (f : (Fin d → R) → ℝ) := V.indicator (step f)

/-- Expected sum of f up to, but excluding, the first exit. -/
def occupation (V : Set (Fin d → R)) (x : Fin d → R) (f : (Fin d → R) → ℝ) : ℝ :=
  ∑' k : ℕ, (killedStep V)^[k] (V.indicator f) x

def killedGreen [DecidableEq R] (V : Set (Fin d → R)) (x y : Fin d → R) : ℝ :=
  occupation V x (fun z => if z = y then 1 else 0)

/-- The kth summand is Eₓ[f(Xₖ) 1{Tᵥ = k}]. Includes an immediate exit at time zero. -/
def atExit (V : Set (Fin d → R)) (x : Fin d → R) (f : (Fin d → R) → ℝ) : ℝ :=
  ∑' k : ℕ, (killedStep V)^[k] (Vᶜ.indicator f) x

end Exit

def latticeDistance {d : ℕ} (x y : Lattice d) : ℝ :=
  Real.sqrt (∑ i, ((x i : ℝ) - (y i : ℝ)) ^ 2)

def torusDistance {d : ℕ} {n : ℕ+} (x y : Torus d n) : ℝ :=
  ∑ i, (min (x i - y i).val (y i - x i).val : ℕ)

/-- Lawler, Theorem 1.5.4, as used at the boundary of the inner box. -/
def Lemma24 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ x y : Lattice d, x ≠ y →
      c / latticeDistance x y ^ (d - 2) ≤ latticeGreen x y ∧
      latticeGreen x y ≤ C / latticeDistance x y ^ (d - 2)

/-- Lawler–Limic, Proposition 4.6.2(a). -/
def Lemma25 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ V : Set (Lattice d), V ⊂ Set.univ → ∀ x y,
    latticeGreen x y = killedGreen V x y + atExit V x (fun z => latticeGreen z y)

/-- Abächerli, Lemma 1.3. The occupation of the constant 1 is the mean exit time. -/
def Lemma26 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (n : ℕ+) (U : Set (Torus d n)), U ⊂ Set.univ → ∀ x y,
    torusGreen x y = killedGreen U x y + atExit U x (fun z => torusGreen z y) -
      occupation U x (fun _ => 1) / ((n : ℕ) : ℝ) ^ d

/-- Abächerli, Proposition 1.4. Graph distance is the sum of cyclic distances. -/
def Lemma27 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∃ c c' c'' : ℝ, 0 < c ∧ 0 < c' ∧ 0 < c'' ∧
    ∀ (n : ℕ+) (x y : Torus d n), x ≠ y →
      let r := ((n : ℕ) : ℝ)
      |torusGreen x y| ≤ c * Real.log r ^ (3 * (d : ℝ) / 2) / torusDistance x y ^ (d - 2) +
        c' * r * (r * Real.log r) ^ (d + 1) * Real.exp (-c'' * Real.log r ^ 2)

def varianceError (d : ℕ) (n : ℕ+) : ℝ :=
  |torusGreen (0 : Torus d n) 0 - variance d|

/-- Equation (17), with an explicit eventual bound for the big O. -/
def DiagonalRate : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop,
    let r := ((n : ℕ) : ℝ)
    varianceError d n ≤ C * Real.log r ^ (3 * (d : ℝ) / 2) / r ^ (d - 2)

/-- The little-o conclusion of (18). -/
def VarianceAtThreshold : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ δ : ℝ,
    Tendsto (fun n => varianceError d n * threshold d n δ ^ 2) atTop (𝓝 0)

end ZeroAverageGFF
