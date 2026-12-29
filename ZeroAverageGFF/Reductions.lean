module

public import ZeroAverageGFF.Projection
public import ZeroAverageGFF.GreenEstimates
public import ZeroAverageGFF.Maxima

/-!
# Proof dependencies

The named propositions below are open inputs. The three reduction theorems
only combine their arguments. No result of the paper is postulated as an axiom.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace ZeroAverageGFF

/-- The canonical infinite-volume Gaussian law must be constructed to use (5). -/
def LatticeExistence : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∃ L : LatticeLaw d, IsGFF latticeGreen L

/-- Separate non-vacuity target for Definition 2.1. -/
def TorusExistence : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∃ P : TorusLaws d, IsTorusGFF P

/-- The union bounds for A and B, using Gaussian tails and (18). -/
def BoundaryEstimate : Prop :=
  VarianceAtThreshold →
  ∀ (d : ℕ), 3 ≤ d → ∀ (P : TorusLaws d) (L : LatticeLaw d) (Q : JointLaws d),
    IsTorusGFF P → IsGFF latticeGreen L → IsCoupling P L Q → ∀ δ : ℝ,
    Tendsto (fun n => prob (Q n) (eventA d n δ)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => prob (Q n) (eventB d n δ)ᶜ) atTop (𝓝 0)

/-- Apply the coupling inequality with ε = a_N γ and let n tend to infinity. -/
def InteriorEstimate : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ Q : JointLaws d, CouplingBound Q →
    ∀ γ : ℝ, 0 < γ → γ < 1 →
      Tendsto (fun n => prob (Q n) (eventC d n γ)ᶜ) atTop (𝓝 0)

theorem lemma41_of_estimates (rate : VarianceAtThreshold) (boundary : BoundaryEstimate)
    (bulk : InteriorEstimate) : Lemma41 := by
  intro d hd P L Q hP hL hQ bound δ γ hγ hγ'
  obtain ⟨ha, hb⟩ := boundary rate d hd P L Q hP hL hQ δ
  exact ⟨ha, hb, bulk d hd Q bound γ hγ hγ'⟩

/-- Equations (7)–(14) yield (6) by sending γ down to zero. -/
def TestEstimate : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (P : TorusLaws d) (L : LatticeLaw d) (Q : JointLaws d),
    IsCoupling P L Q → GoodEvents Q → (∃ η, BoxLimit L η) → TestComparison Q

/-- Choose a determining family as in Resnick, then truncate the series for ρ. -/
def VagueCriterion : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ Q : JointLaws d, TestComparison Q → CloseInProbability Q

theorem lemma31_of_comparison (coupling : Lemma28) (events : Lemma41)
    (lattice : Equation5) (test : TestEstimate) (criterion : VagueCriterion) : Lemma31 := by
  intro d hd P L hP hL
  obtain ⟨Q, hQ, bound⟩ := coupling d hd P L hP hL
  have good := events d hd P L Q hP hL hQ bound
  exact ⟨Q, hQ, criterion d hd Q (test d hd P L Q hQ good (lattice d hd L hL))⟩

/-- Slutsky's transfer in the varying coupling spaces of §3. -/
def SlutskyStep : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (P : TorusLaws d) (L : LatticeLaw d) (Q : JointLaws d),
    IsCoupling P L Q → CloseInProbability Q → ∀ η, BoxLimit L η →
      Tendsto (fun n => (P n).map etaTilde) atTop (𝓝 η)

/-- The projected Poisson law has the prescribed intensity on the continuous torus. -/
def ProjectPoisson : Prop :=
  ∀ (d : ℕ) (η : ProbabilityMeasure (BoxProcess d)), IsPoisson (boxIntensity d) η →
    IsPoisson (intensity d) (η.map projectPoints)

theorem theorem22_of_comparison (existsLaw : LatticeExistence) (lattice : Equation5)
    (comparison : Lemma31) (slutsky : SlutskyStep) (push : ProjectPoisson) : Theorem22 := by
  intro d hd P hP
  obtain ⟨L, hL⟩ := existsLaw d hd
  obtain ⟨η, hη⟩ := lattice d hd L hL
  obtain ⟨Q, hQ, close⟩ := comparison d hd P L hP hL
  exact ⟨η.map projectPoints, push d η hη.1,
    project_limit P η (slutsky d hd P L Q hQ close η hη)⟩

end ZeroAverageGFF
