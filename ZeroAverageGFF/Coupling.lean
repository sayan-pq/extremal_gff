module

public import ZeroAverageGFF.Main

/-! # The coupling in Lemma 2.8 and the three events of Lemma 4.1 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace ZeroAverageGFF

abbrev PairFields (d : ℕ) (n : ℕ+) := (Torus d n → ℝ) × (Lattice d → ℝ)
abbrev JointLaws (d : ℕ) := (n : ℕ+) → ProbabilityMeasure (PairFields d n)

variable {d : ℕ} {n : ℕ+}

def IsCoupling (P : TorusLaws d) (L : LatticeLaw d) (Q : JointLaws d) : Prop :=
  ∀ n, (Q n).map Prod.fst = P n ∧ (Q n).map Prod.snd = L

/-- Rₙ = (n^(3/4), n − n^(3/4)]ᵈ ∩ ℤᵈ. Index Vₙ by its bijection with the torus. -/
def interior (x : Torus d n) : Prop :=
  let r := ((n : ℕ) : ℝ)
  let b := r ^ (3 / 4 : ℝ)
  ∀ i, b < ((x i).val : ℝ) ∧ ((x i).val : ℝ) ≤ r - b

/-- One pair of constants works simultaneously for all n and all ε > 0. -/
def CouplingBound (Q : JointLaws d) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n : ℕ+) (ε : ℝ), 0 < ε →
    prob (Q n) {ω | ∃ x, interior x ∧ ε ≤ |ω.1 x - ω.2 (liftSite x)|} ≤
      4 * ((n : ℕ) : ℝ) ^ d * Real.exp (-c₁ * ε ^ 2 * ((n : ℕ) : ℝ) ^ c₂)

/-- Abächerli's coupling, specialized to β = 3/4 (Lemma 2.8). -/
def Lemma28 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (P : TorusLaws d) (L : LatticeLaw d),
    IsTorusGFF P → IsGFF latticeGreen L →
    ∃ Q : JointLaws d, IsCoupling P L Q ∧ CouplingBound Q

def eventA (d : ℕ) (n : ℕ+) (δ : ℝ) : Set (PairFields d n) :=
  {ω | ∀ x : Torus d n, ¬ interior x → mark d n (ω.1 x) ≤ δ}

def eventB (d : ℕ) (n : ℕ+) (δ : ℝ) : Set (PairFields d n) :=
  {ω | ∀ x : Torus d n, ¬ interior x → mark d n (ω.2 (liftSite x)) ≤ δ}

def eventC (d : ℕ) (n : ℕ+) (γ : ℝ) : Set (PairFields d n) :=
  {ω | ∀ x : Torus d n, interior x → |mark d n (ω.1 x) - mark d n (ω.2 (liftSite x))| ≤ γ}

/-- Since probabilities are nonnegative, limsup = 0 is equivalent to convergence to 0. -/
def GoodEvents (Q : JointLaws d) : Prop :=
  ∀ δ γ : ℝ, 0 < γ → γ < 1 →
    Tendsto (fun n => prob (Q n) (eventA d n δ)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => prob (Q n) (eventB d n δ)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => prob (Q n) (eventC d n γ)ᶜ) atTop (𝓝 0)

/-- Lemma 4.1, for any coupling satisfying the bound of Lemma 2.8. -/
def Lemma41 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (P : TorusLaws d) (L : LatticeLaw d) (Q : JointLaws d),
    IsTorusGFF P → IsGFF latticeGreen L → IsCoupling P L Q → CouplingBound Q → GoodEvents Q

end ZeroAverageGFF
