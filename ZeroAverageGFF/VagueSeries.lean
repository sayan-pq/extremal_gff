module
public import ZeroAverageGFF.CountMeasurable

/-! # Truncation of the vague metric in Lemma 3.1 -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology

namespace ZeroAverageGFF

theorem rho_small_of_prefix {d : ℕ} (h : ℕ → Test d) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ > (0 : ℝ), ∀ μ ν : BoxProcess d,
      (∀ i < N, |μ.eval (h i) - ν.eval (h i)| < δ) → rho h μ ν < ε := by
  let w := fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)
  have ws : Summable w := by
    simpa only [w, pow_succ] using
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right (1/2)
  obtain ⟨N, hN⟩ := (tendsto_sum_nat_add w).eventually_lt_const (half_pos hε) |>.exists
  let δ := ε / (2 * (N + 1 : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨N, δ, hδ, ?_⟩
  intro μ ν hp
  let f := fun i => w i * min |μ.eval (h i) - ν.eval (h i)| 1
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have hfw (i) : f i ≤ w i := by
    unfold f
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_right _ 1) (hw i)
  have hfn (i) : 0 ≤ f i := mul_nonneg (hw i) (le_min (abs_nonneg _) zero_le_one)
  have hf := Summable.of_nonneg_of_le hfn hfw ws
  have htail : (∑' i, f (i + N)) < ε / 2 := by
    refine (Summable.tsum_le_tsum (fun i => hfw (i+N))
      ((summable_nat_add_iff N).mpr hf) ((summable_nat_add_iff N).mpr ws)).trans_lt hN
  have hprefix : ∑ i ∈ range N, f i ≤ (N : ℝ) * δ := by
    have he : (∑ _i ∈ range N, δ) = (N : ℝ) * δ := by simp
    rw [← he]
    apply sum_le_sum
    intro i hi
    have ht : w i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hp i (mem_range.mp hi)).le)
      (hw i)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hδ.le)
  have hb : (N : ℝ) * δ ≤ ε / 2 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  change (∑' i, f i) < ε
  rw [← hf.sum_add_tsum_nat_add N]
  linarith

/-- Once the determining family has been constructed, the probability estimate
uses only a finite union bound and the uniform bound on the geometric tail. -/
theorem vagueCriterion_of_family
    (family : ∀ d : ℕ, 3 ≤ d → ∃ h : ℕ → Test d, MetrizesVague h) : VagueCriterion := by
  intro d hd Q htest
  obtain ⟨h, hm⟩ := family d hd
  refine ⟨h, hm, ?_⟩
  intro ε hε
  obtain ⟨N, δ, hδ, hp⟩ := rho_small_of_prefix h hε
  let A (n : ℕ+) (i : ℕ) :=
    {ω : PairFields d n | δ ≤ |(etaTilde ω.1).eval (h i) - (zeta n ω.2).eval (h i)|}
  have ht (i : ℕ) : Tendsto (fun n => prob (Q n) (A n i)) atTop (𝓝 0) :=
    htest (h i) (hm.1 i) δ hδ
  have hs : Tendsto (fun n => ∑ i ∈ range N, prob (Q n) (A n i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range N) (fun i _ => ht i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
  · exact fun _ => measureReal_nonneg
  intro n
  refine (measureReal_mono ?_ (measure_ne_top (Q n).toMeasure _)).trans
    (measureReal_biUnion_finset_le (range N) (A n))
  intro ω hω
  by_contra hn
  change ε ≤ rho h (etaTilde ω.1) (zeta n ω.2) at hω
  apply (not_lt_of_ge hω)
  apply hp
  intro i hi
  exact lt_of_not_ge (fun he => hn (Set.mem_iUnion.mpr ⟨i,
    Set.mem_iUnion.mpr ⟨mem_range.mpr hi, he⟩⟩))

end ZeroAverageGFF
