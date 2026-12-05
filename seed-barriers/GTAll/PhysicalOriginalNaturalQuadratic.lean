import GTAll.PhysicalPayoffsOnOriginalCalendar
import GTAll.PhysicalSimultaneousPayoffVersions
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue

/-- On the original product of clock lifetimes, in the filtration generated
by actual announced oriented pairings, compensate every ring and its square.
All path identifications are simultaneous in the continuous horizon. -/
theorem original_physical_natural_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    {g F G : ℝ → ℝ} (cg : Continuous g) (df : ∀ x,HasDerivAt F (g x) x) (dg : ∀ x,HasDerivAt G ((g x)^2) x) :
    let n := k+1
    let P := clockProduct (endCount n)
    let f := markedRingFiltration owner R seed n
    ∃ M B : NNReal → (Fin (endCount n) → ℝ) → ℝ,Martingale M f P ∧
      Martingale (fun t w => (M t w)^2-B t w) f P ∧ Adapted f B ∧
      ∀ᵐ w ∂P,(∀ t,M t w=actualJumpPay owner R seed n g t w-actualExposure owner R seed n g t w ∧
          B t w=actualExposure owner R seed n (fun x => (g x)^2) t w) ∧
        B 0 w=0 ∧ Continuous (fun t => B t w) ∧ Monotone (fun t => B t w) := by
  intro n P f
  let valid := reserve_valid owner R seed
  let pairs := rankPairs (reserveEnd owner R seed) (addMark owner R seed) valid n ∅ (Function.Embedding.refl _)
  let H := fun r => stoppedPairCount owner R seed ∅ (pairs r)
  let S := fun r => univ.filter (fun i : Fin n => i.val<H r)
  let Q := (rankLaw n).prod (waitingVectorLaw n)
  let L := rankSectionFiltration (fun r => rankCalendarFiltration n (H r))
  let X := fun (t : NNReal) (p : RankTape n × (Fin n → ℝ)) => ∑ i ∈ S p.1,weightedAtRank g F i t p.2
  let C := fun (t : NNReal) (p : RankTape n × (Fin n → ℝ)) => -(∑ i ∈ S p.1,negBracketAtRank G i t p.2)
  obtain ⟨U,law,records,past⟩ := original_marked_past_on_joint_calendar n owner R seed
  obtain ⟨J,adJ,jump⟩ := simultaneous_weighted_jump owner R seed n g cg
  obtain ⟨A,adA,exposure⟩ := simultaneous_weighted_exposure owner R seed n (endCount_eq n) cg df
  obtain ⟨B,adB,bracket⟩ := simultaneous_weighted_exposure owner R seed n (endCount_eq n) (cg.pow 2) dg
  let M := fun (t : NNReal) w => J t w-A t w
  have am : Adapted f M := fun t => (adJ t).sub (adA t)
  have mx : Martingale X L Q := weighted_at_random_physical_rank k H cg df
  have sq : Martingale (fun t p => (X t p)^2-C t p) L Q := by
    simpa only [X,C,sub_neg_eq_add] using random_physical_rank_quadratic_compensation k H cg df dg
  have joint : ∀ᵐ w ∂P,∀ t,M t w=X t (U w) ∧ B t w=C t (U w) := by
    filter_upwards [records,jump,exposure,bracket,original_stopped_weighted_exposure owner R seed n (endCount_eq n)]
      with w rec jr ar br int
    intro t
    let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
    have one := rank_jump_and_cost_agree w p (U w).2 (H (U w).1) _ rec t cg df
    have two := rank_jump_and_cost_agree w p (U w).2 (H (U w).1) _ rec t (cg.pow 2) dg
    have ax := (ar t).trans ((int g cg t t.coe_nonneg).trans one.2)
    have bx := (br t).trans ((int _ (cg.pow 2) t t.coe_nonneg).trans two.2)
    refine ⟨?_,bx⟩
    change J t w-A t w=∑ i ∈ S (U w).1,weightedAtRank g F i t (U w).2
    rw [(jr t).trans one.1,ax,calendar_weighted_total,sub_neg_eq_add]
  have eqM (t) : M t=ᵐ[P] X t ∘ U := joint.mono fun w hw => (hw t).1
  have eqS (t) : (fun w => (M t w)^2-B t w)=ᵐ[P] (fun p => (X t p)^2-C t p) ∘ U :=
    joint.mono fun w hw => by simp only [Function.comp_apply,(hw t).1,(hw t).2]
  refine ⟨M,B,martingale_descent_through_original_observations P Q U law f L M X am mx eqM past,
    martingale_descent_through_original_observations P Q U law f L _ _ (fun t => ((am t).pow 2).sub (adB t)) sq eqS past,
    adB,?_⟩
  filter_upwards [joint,jump,exposure,bracket] with w both j a b
  have same : (fun t => B t w)=(fun t => C t (U w)) := funext fun t => (both t).2
  refine ⟨fun t => ⟨congrArg₂ (·-·) (j t) (a t),b t⟩,?_⟩
  simpa only [←same,←(both 0).2] using (show C 0 (U w)=0 ∧ Continuous (fun t => C t (U w)) ∧ Monotone (fun t => C t (U w))
    from calendar_bracket_paths (S (U w).1) (U w).2 dg)
end GTAll.Clocks
