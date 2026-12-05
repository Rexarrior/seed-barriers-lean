import GTAll.PhysicalRankCountAdapted
import GTAll.PhysicalSingleCountingCompensator
namespace GTAll.Clocks
open MeasureTheory Set Finset

noncomputable def waitingVectorLaw (k : ℕ) := Measure.pi (fun i : Fin k => gapLaw (otherPartners i))
instance waitingVectorProbability (k : ℕ) : IsProbabilityMeasure (waitingVectorLaw k) := by
  unfold waitingVectorLaw; infer_instance

private theorem isolated_count_matches {k : ℕ} (i : Fin (k+1)) (t : NNReal) (w : Fin (k+1) → ℝ)
    (positive : 0<w i) :
    let p := isolatedGap i w
    let u := gapAge i t p.1
    (if p.2≤(u:ℝ) then (1:ℝ) else 0)-((otherPartners i:ℝ)+1)*min (u:ℝ) (max 0 p.2)=
      netAtRank i t w := by
  intro p u
  have val : p.2=w i := rfl
  have entry : rankEntry ((isolatedGap i).symm (p.1,0)) i=rankEntry w i := by
    have h := rank_entry_frozen i p.1 0 p.2 i le_rfl
    simpa only [Prod.mk.eta,p,MeasurableEquiv.symm_apply_apply] using h
  have age : (u:ℝ)=max ((t:ℝ)-rankEntry w i) 0 := by
    rw [show (u:ℝ)=max ((t:ℝ)-rankEntry ((isolatedGap i).symm (p.1,0)) i) 0 from rfl,entry]
  rw [val,age,max_eq_right positive.le]
  unfold netAtRank countAtRank exposureAtRank rankFinish
  rw [max_eq_right positive.le]
  by_cases begun : rankEntry w i≤t
  · rw [max_eq_left (sub_nonneg.mpr begun),min_eq_right begun]
    by_cases over : rankEntry w i+w i≤t
    · have small : w i≤(t:ℝ)-rankEntry w i := by linarith
      simp [over,small,min_eq_right small,min_eq_right over]
    · have big : ¬w i≤(t:ℝ)-rankEntry w i := by linarith
      simp [over,big,min_eq_left (le_of_not_ge big),min_eq_left (le_of_not_ge over)]
  · have late : ¬rankEntry w i+w i≤t := by linarith
    simp [max_eq_right (by linarith : (t:ℝ)-rankEntry w i≤0),not_le_of_gt positive,
      min_eq_left positive.le,late,min_eq_left (le_of_not_ge late),min_eq_left (le_of_not_ge begun)]

theorem counting_at_each_physical_rank {k h : ℕ} (i : Fin (k+1)) (live : i.val<h) :
    Martingale (netAtRank i) (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  let Q := waitingVectorLaw (k+1)
  let e := isolatedGap i
  let Z (u : NNReal) (x : ℝ) := (if x≤(u:ℝ) then (1:ℝ) else 0)-
    ((otherPartners i:ℝ)+1)*min (u:ℝ) (max 0 x)
  have pos : ∀ᵐ w ∂Q,0<w i :=
    (coordinate_law (fun j : Fin (k+1) => gapLaw (otherPartners j)) i).quasiMeasurePreserving.ae (gap_positive _)
  have agree (t : NNReal) : (fun w => Z (gapAge i t (e w).1) (e w).2)=ᵐ[Q] netAtRank i t :=
    pos.mono fun w hw => isolated_count_matches i t w hw
  have int (t : NNReal) : Integrable (netAtRank i t) Q := net_at_rank_integrable i live t Q
  have ad := net_at_rank_adapted i live
  refine ⟨ad,?_⟩
  intro s t st
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((rankCalendarFiltration (k+1) h).le s)
    (int t) (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E past _
  have event := (rankCalendarFiltration (k+1) h).le s _ past
  have incr := independent_coordinate_past_test i (gapAge i s) (gapAge i t)
    (fun y => Real.toNNReal_mono (sub_le_sub_right (show (s:ℝ)≤t from st) _))
    (fun _ => Z) (fun _ => (residual_count_compensator (otherPartners i)).1) E event
    (rank_calendar_past_surviving h i s past) (by
      intro u hu
      rcases hu with eq|eq
      · subst u;exact (int s).congr (agree s).symm
      · have id : u=gapAge i t := Set.mem_singleton_iff.mp eq
        subst u;exact (int t).congr (agree t).symm)
  have replace (u : NNReal) :
      (∫ w in E,Z (gapAge i u (e w).1) (e w).2 ∂Q)=∫ w in E,netAtRank i u w ∂Q :=
    integral_congr_ae (ae_restrict_of_ae (agree u))
  exact (replace s).symm.trans (incr.trans (replace t))

/-- The full compensated count is a genuine continuous-time conditional-
expectation martingale for every fixed rank cutoff, under the exact product of
the physical waiting laws. The filtration reports the marked rank calendar,
and the sum includes all in-scope physical stages. -/
theorem counting_at_all_physical_ranks (k h : ℕ) :
    Martingale (fun t w => ∑ i ∈ univ.filter (fun i : Fin (k+1) => i.val<h),netAtRank i t w)
      (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  let S := univ.filter (fun i : Fin (k+1) => i.val<h)
  have sum (s : Finset (Fin (k+1))) (sub : s⊆S) :
      Martingale (fun t w => ∑ i ∈ s,netAtRank i t w)
        (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
    induction s using Finset.induction_on with
    | empty => simpa using martingale_zero ℝ (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1))
    | @insert b s out ih =>
      have yes : b∈S := sub (Finset.mem_insert_self b s)
      have summ := (counting_at_each_physical_rank b (Finset.mem_filter.mp yes).2).add
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) sub))
      simpa only [Finset.sum_insert out,Pi.add_apply] using summ
  exact sum S (fun _ a => a)
end GTAll.Clocks
