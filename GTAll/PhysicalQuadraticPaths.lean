import GTAll.PhysicalStoppedRankQuadratic
namespace GTAll.Clocks
open MeasureTheory Finset

theorem rank_bracket_clamp {n : ℕ} (i : Fin n) (G : ℝ → ℝ) (t : NNReal) (w : Fin n → ℝ) :
    -negBracketAtRank G i t w=((otherPartners i:ℝ)+1)*
      (G (max (rankEntry w i) (min (t:ℝ) (rankFinish w i)))-G (rankEntry w i)) := by
  have order : rankEntry w i≤rankFinish w i := le_add_of_nonneg_right (le_max_left _ _)
  by_cases early : (t:ℝ)≤rankEntry w i
  · simp [negBracketAtRank,weightedAtRank,clippedEntry,clippedFinish,min_eq_left early,
      min_eq_left (early.trans order),max_eq_left early]
  · have begun := (lt_of_not_ge early).le
    simp [negBracketAtRank,weightedAtRank,clippedEntry,clippedFinish,min_eq_right begun,max_eq_right (le_min begun order)]

theorem calendar_bracket_paths {n : ℕ} (s : Finset (Fin n)) (w : Fin n → ℝ) {g G : ℝ → ℝ}
    (dg : ∀ u,HasDerivAt G ((g u)^2) u) :
    let V := fun (t : NNReal) => -(∑ i ∈ s,negBracketAtRank G i t w)
    V 0=0 ∧ Continuous V ∧ Monotone V := by
  intro V
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun u => (dg u).continuousAt
  have mg : Monotone G := monotone_of_deriv_nonneg (fun x => (dg x).differentiableAt)
    (fun x => by rw [(dg x).deriv];exact sq_nonneg _)
  have eq : V=fun (t : NNReal) => ∑ i ∈ s,((otherPartners i:ℝ)+1)*
      (G (max (rankEntry w i) (min (t:ℝ) (rankFinish w i)))-G (rankEntry w i)) := by
    funext t
    simp only [V,←sum_neg_distrib,rank_bracket_clamp]
  rw [eq]
  refine ⟨?_,continuous_finset_sum _ (fun i _ => ?_),?_⟩
  · apply sum_eq_zero
    intro i _
    have a := rank_entry_nonneg w i
    have b : 0≤rankFinish w i := a.trans (le_add_of_nonneg_right (le_max_left _ _))
    simp [min_eq_left b,max_eq_left a]
  · exact continuous_const.mul ((cg.comp (continuous_const.max (NNReal.continuous_coe.min continuous_const))).sub continuous_const)
  · intro t u tu
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sub_le_sub_right (mg (max_le_max_left _ (min_le_min_right _ (show (t:ℝ)≤u from tu)))) _
end GTAll.Clocks
