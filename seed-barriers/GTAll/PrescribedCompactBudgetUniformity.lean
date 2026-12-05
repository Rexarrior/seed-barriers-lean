import GTAll.PrescribedWindowAllBudgets
import Mathlib.Topology.Sequences

namespace GTAll.GaussianLimit
open Filter Topology Set

/-- Compact uniformity for a varying finite set of integer budgets. No
monotonicity of the physical stopping probability in the budget is required.
A rounded budget realizes each comparison coordinate on unused sizes. -/
theorem uniform_on_bounded_coordinates {I : ℕ → Type*} [∀ n,Nonempty (I n)]
    (x p : ∀ n,I n → ℝ) (G : ℝ → ℝ) (cont : Continuous G)
    (attain : ∀ y : ℝ,∃ a : ∀ n,I n,Tendsto (fun n => x n (a n)) atTop (𝓝 y))
    (moving : ∀ a : ∀ n,I n,∀ y,Tendsto (fun n => x n (a n)) atTop (𝓝 y) →
      Tendsto (fun n => p n (a n)) atTop (𝓝 (G y))) (X : ℝ) :
    ∀ ε>0,∀ᶠ n in atTop,∀ a,|x n a|≤X → |p n a-G (x n a)|<ε := by
  classical
  intro ε ep
  by_contra fail
  have freq : ∃ᶠ n in atTop,∃ a,|x n a|≤X ∧ ε≤|p n a-G (x n a)| := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using fail
  obtain ⟨φ,inc,hφ⟩ := extraction_of_frequently_atTop freq
  let bad n := ∃ a,|x n a|≤X ∧ ε≤|p n a-G (x n a)|
  let witness (n : ℕ) : I n := if h : bad n then h.choose else Classical.choice inferInstance
  have valid (n : ℕ) (h : bad n) : |x n (witness n)|≤X ∧ ε≤|p n (witness n)-G (x n (witness n))| := by
    simpa only [witness,dif_pos h] using h.choose_spec
  let u n := x n (witness n)
  have compact : ∀ j,u (φ j)∈Icc (-X) X := fun j => abs_le.mp (valid _ (hφ j)).1
  obtain ⟨y,_,ψ,incψ,lim⟩ := isCompact_Icc.isSeqCompact compact
  let η := φ ∘ ψ
  have strict : StrictMono η := inc.comp incψ
  have near : Tendsto (fun j => u (η j)) atTop (𝓝 y) := lim
  obtain ⟨defaultA,defaultC⟩ := attain y
  let a n := if n∈Set.range η then witness n else defaultA n
  have agree j : a (η j)=witness (η j) := if_pos (Set.mem_range_self j)
  have conv : Tendsto (fun n => x n (a n)) atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro δ dp
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp near δ dp)
    filter_upwards [eventually_ge_atTop (η N),Metric.tendsto_nhds.mp defaultC δ dp] with n large good
    by_cases r : n∈Set.range η
    · obtain ⟨j,rfl⟩ := r
      rw [agree]
      exact hN j (strict.le_iff_le.mp large)
    · simpa only [a,if_neg r] using good
  have low := moving a y conv
  have high := cont.continuousAt.tendsto.comp conv
  have delta := low.sub high
  rw [sub_self] at delta
  have small := (delta.comp strict.tendsto_atTop).eventually (Metric.ball_mem_nhds (0:ℝ) ep)
  obtain ⟨j,hj⟩ := small.exists
  change dist (p (η j) (a (η j))-G (x (η j) (a (η j)))) 0<ε at hj
  rw [Real.dist_eq,sub_zero,agree] at hj
  exact (not_lt_of_ge (valid _ (hφ (ψ j))).2) hj

end GTAll.GaussianLimit
