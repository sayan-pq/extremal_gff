module

public import ZeroAverageGFF.Coupling
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Tactic.Positivity

/-! # The processes on the cube, equations (5) and (6), and Lemma 3.1 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology CompactlySupported

namespace ZeroAverageGFF

abbrev Cube (d : ℕ) := Fin d → unitInterval
abbrev BoxE (d : ℕ) := Cube d × WithTop ℝ
abbrev BoxProcess (d : ℕ) := PointMeasure (BoxE d)
abbrev Test (d : ℕ) := C_c(BoxE d, ℝ)

variable {d : ℕ} {n : ℕ+}

def cubePosition (x : Torus d n) : Cube d := fun i =>
  ⟨((x i).val : ℝ) / ((n : ℕ) : ℝ), div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast (x i).val_lt.le) (by positivity)⟩

def project (p : BoxE d) : E d := (fun i => ((p.1 i : ℝ) : UnitAddCircle), p.2)

theorem project_position (x : Torus d n) (z : WithTop ℝ) :
    project (cubePosition x, z) = (position x, z) := rfl

def boxIntensity (d : ℕ) : Measure (BoxE d) :=
  (volume : Measure (Cube d)).prod heightIntensity

def etaTilde (ψ : Torus d n → ℝ) : BoxProcess d :=
  PointMeasure.atoms (fun x => (cubePosition x, (mark d n (ψ x) : WithTop ℝ)))

def zeta (n : ℕ+) (φ : Lattice d → ℝ) : BoxProcess d :=
  PointMeasure.atoms (fun x : Torus d n =>
    (cubePosition x, (mark d n (φ (liftSite x)) : WithTop ℝ)))

theorem continuous_etaTilde : Continuous (etaTilde (d := d) (n := n)) := by
  apply PointMeasure.continuous_atoms.comp
  exact continuous_pi fun x => continuous_const.prodMk
    (WithTop.continuous_coe.comp (((continuous_apply x).sub continuous_const).div_const _))

theorem continuous_zeta : Continuous (zeta (d := d) n) := by
  apply PointMeasure.continuous_atoms.comp
  exact continuous_pi fun x => continuous_const.prodMk
    (WithTop.continuous_coe.comp
      (((continuous_apply (liftSite x)).sub continuous_const).div_const _))

def BoxLimit (L : LatticeLaw d) (η : ProbabilityMeasure (BoxProcess d)) : Prop :=
  IsPoisson (boxIntensity d) η ∧ Tendsto (fun n => L.map (zeta n)) atTop (𝓝 η)

/-- Chiarini, Cipriani and Hazra (2015), equation (5). -/
def Equation5 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ L : LatticeLaw d, IsGFF latticeGreen L →
    ∃ η, BoxLimit L η

/-- The height Lipschitz bound used in (12), uniform over locations. -/
def IsTest (g : Test d) : Prop :=
  (∀ p, 0 ≤ g p) ∧
  (∃ δ : ℝ, ∀ (u : Cube d) (z : ℝ), z ≤ δ → g (u, z) = 0) ∧
  (∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Cube d) (z w : ℝ), |g (u, z) - g (u, w)| ≤ K * |z - w|)

/-- Equation (6), stated for each test function individually. -/
def TestComparison (Q : JointLaws d) : Prop :=
  ∀ g : Test d, IsTest g → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => prob (Q n) {ω |
      ε ≤ |(etaTilde ω.1).eval g - (zeta n ω.2).eval g|}) atTop (𝓝 0)

/-- Section 3 uses a countable family of tests, indexed here starting at zero. -/
def rho (h : ℕ → Test d) (μ ν : BoxProcess d) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * min |μ.eval (h i) - ν.eval (h i)| 1

/-- Require the series to be a metric inducing exactly our vague topology.
In particular the zero family cannot serve as a witness. -/
def MetrizesVague (h : ℕ → Test d) : Prop :=
  (∀ i, IsTest (h i)) ∧ ∃ m : MetricSpace (BoxProcess d),
    m.toUniformSpace.toTopologicalSpace = inferInstanceAs (TopologicalSpace (BoxProcess d)) ∧
    (∀ μ ν, m.dist μ ν = rho h μ ν)

def CloseInProbability (Q : JointLaws d) : Prop :=
  ∃ h : ℕ → Test d, MetrizesVague h ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => prob (Q n) {ω | ε ≤ rho h (etaTilde ω.1) (zeta n ω.2)})
      atTop (𝓝 0)

/-- Lemma 3.1. A single sequence of couplings must work for every tolerance. -/
def Lemma31 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (P : TorusLaws d) (L : LatticeLaw d),
    IsTorusGFF P → IsGFF latticeGreen L →
    ∃ Q : JointLaws d, IsCoupling P L Q ∧ CloseInProbability Q

end ZeroAverageGFF
