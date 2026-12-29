module
public import ZeroAverageGFF.HeatEvolution

/-! # Integrating the heat equation to obtain the centered Green equation -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory Finset
open scoped Topology

namespace ZeroAverageGFF

def TorusHeatRelaxation : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (n : ℕ+) (x y : Torus d n),
    IntegrableOn (fun t => heatKernel t x y - 1 / ((n : ℕ) : ℝ)^d) (Ioi 0) ∧
    Tendsto (fun t => heatKernel t x y) atTop (𝓝 (1 / ((n : ℕ) : ℝ)^d))

private theorem step_integral {d : ℕ} {n : ℕ+} {μ : Measure ℝ}
    (F : Torus d n → ℝ → ℝ) (h : ∀ z, Integrable (F z) μ) (x : Torus d n) :
    Integrable (fun t => step (fun z => F z t) x) μ ∧
      (∫ t, step (fun z => F z t) x ∂μ) = step (fun z => ∫ t, F z t ∂μ) x := by
  let f := fun (i : Fin d) (t : ℝ) => F (x + Pi.single i 1) t + F (x - Pi.single i 1) t
  have hf (i : Fin d) : Integrable (f i) μ := (h _).add (h _)
  have hs : Integrable (fun t => ∑ i : Fin d, f i t) μ :=
    integrable_finsetSum _ fun i _ => hf i
  constructor
  · exact hs.div_const _
  · unfold step
    rw [integral_div, integral_finsetSum _ (fun i _ => hf i)]
    congr 1
    exact sum_congr rfl fun i _ => integral_add (h _) (h _)

theorem torusGreenEquation_of_relaxation (h : TorusHeatRelaxation) : TorusGreenEquation := by
  intro d hd n x y
  let c := 1 / ((n : ℕ) : ℝ)^d
  let F := fun (z : Torus d n) t => heatKernel t z y - c
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hi (z) : Integrable (F z) μ := (h d hd n z y).1
  obtain ⟨hsi, hseq⟩ := step_integral F hi x
  have hconst : step (fun _ : Torus d n => c) x = c := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    simp only [step, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have he (t) : step (fun z => F z t) x - F x t =
      step (fun z => heatKernel t z y) x - heatKernel t x y := by
    have eq : (fun z : Torus d n => heatKernel t z y) = (fun z => F z t) + fun _ => c := by
      funext z
      simp [F]
    have hs := congrFun (step_add (fun z => F z t) (fun _ => c)) x
    rw [← eq, Pi.add_apply, hconst] at hs
    unfold F
    linarith
  have hderiv (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (F x) (step (fun z => F z t) x - F x t) t := by
    rw [he]
    exact (hasDerivAt_heatKernel t x y).sub_const c
  have hlim : Tendsto (F x) atTop (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun t => heatKernel t x y) atTop (𝓝 c) from (h d hd n x y).2).sub_const c
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hsi.sub (hi x)) hlim
  change (∫ t, (step (fun z => F z t) x - F x t) ∂μ) = 0 - F x 0 at hFTC
  rw [integral_sub hsi (hi x), hseq] at hFTC
  change step (fun z => torusGreen z y) x - torusGreen x y = 0 - (heatKernel 0 x y - c) at hFTC
  rw [heatKernel_zero] at hFTC
  change torusGreen x y = ((if x = y then 1 else 0) - c) + _
  linarith only [hFTC]

theorem lemma_2_6_of_relaxation (h : TorusHeatRelaxation) : Lemma26 :=
  lemma_2_6_of_poisson_equation (torusGreenEquation_of_relaxation h)


theorem transition_row_sum {d : ℕ} {n : ℕ+} (hd : 0 < d) (k : ℕ) (x : Torus d n) :
    (∑ y : Torus d n, transition k x y) = 1 := by
  classical
  induction k generalizing x with
  | zero => simp [transition_zero]
  | succ k ih =>
    simp_rw [transition_succ]
    rw [← step_sum]
    simp_rw [ih]
    have hp : (0 : ℝ) < d := by exact_mod_cast hd
    simp [step, ← two_mul, mul_comm (d : ℝ) 2, hp.ne']

theorem heatKernel_row_sum {d : ℕ} {n : ℕ+} (hd : 0 < d) (t : ℝ) (x : Torus d n) :
    (∑ y : Torus d n, heatKernel t x y) = 1 := by
  unfold heatKernel
  rw [← Summable.tsum_finsetSum (fun y _ => heatKernel_summable t x y)]
  simp_rw [← mul_sum, transition_row_sum hd, mul_one, mul_div_assoc]
  rw [tsum_mul_left, ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) t, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  simp

theorem heatKernel_nonneg {d : ℕ} {n : ℕ+} {t : ℝ} (ht : 0 ≤ t) (x y : Torus d n) :
    0 ≤ heatKernel t x y :=
  tsum_nonneg fun k => mul_nonneg (by positivity) (transition_nonneg k x y)


theorem heatKernel_translate {d : ℕ} {n : ℕ+} (t : ℝ) (x y a : Torus d n) :
    heatKernel t (x+a) (y+a) = heatKernel t x y := by
  unfold heatKernel
  simp_rw [transition_translate]

theorem heatKernel_column_sum {d : ℕ} {n : ℕ+} (hd : 0 < d) (t : ℝ) (y : Torus d n) :
    (∑ x : Torus d n, heatKernel t x y) = 1 := by
  calc
    _ = ∑ x : Torus d n, heatKernel t 0 (y-x) := by
      apply sum_congr rfl
      intro x _
      simpa only [zero_add, sub_add_cancel] using heatKernel_translate t 0 (y-x) x
    _ = ∑ x : Torus d n, heatKernel t 0 x := (Equiv.subLeft y).sum_comp _
    _ = 1 := heatKernel_row_sum hd t 0

end ZeroAverageGFF
