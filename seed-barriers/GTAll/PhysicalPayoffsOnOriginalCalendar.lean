import GTAll.PhysicalRankExposureSum
import GTAll.PhysicalAllMarkedPastEvents
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue

noncomputable def actualJumpPay {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ)
    (g : ℝ → ℝ) (t : NNReal) (w : Fin n → ℝ) :=
  ((activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))).map
    (fun e => if w e.2≤(t:ℝ) then g (w e.2) else 0)).sum

noncomputable def actualExposure {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ)
    (g : ℝ → ℝ) (t : NNReal) (w : Fin n → ℝ) :=
  ∫ x in (0:ℝ)..min (t:ℝ) (haltTime owner R seed k w),
    g x*((n:ℝ)-1-2*ringsBefore w (activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))) x)

theorem rank_jump_and_cost_agree {n : ℕ} {E : Type*} (time : E → ℝ) (p : List (E × E))
    (w : Fin n → ℝ) (H : ℕ) (mark : Fin n → E × E)
    (records : p.map (fun e => (e,time e.2))=(List.ofFn (fun i => (mark i,rankFinish w i))).take H)
    (t : NNReal) {g F : ℝ → ℝ} (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) :
    (p.map (fun e => if time e.2≤(t:ℝ) then g (time e.2) else 0)).sum=
      ∑ i ∈ univ.filter (fun i : Fin n => i.val<H),countAtRank i t w*g (clippedFinish i t w) ∧
    stageExposureSum time g t 0 ((endCount n:ℝ)-1) p=
      -(∑ i ∈ univ.filter (fun i : Fin n => i.val<H),negBracketAtRank F i t w) := by
  have dates : p.map (fun e => time e.2)=(List.ofFn (rankFinish w)).take H := by
    simpa only [List.map_map,List.map_take,List.map_ofFn,Function.comp_def] using congrArg (List.map Prod.snd) records
  constructor
  · let pay := fun d : ℝ => if d≤(t:ℝ) then g d else 0
    have mapped := congrArg (fun l => (l.map pay).sum) dates
    simp only [List.map_map,List.map_take,List.map_ofFn,List.sum_take_ofFn] at mapped
    refine mapped.trans (sum_congr rfl (fun i _ => ?_))
    by_cases hit : rankFinish w i≤t <;> simp [pay,Function.comp_def,countAtRank,clippedFinish,hit,min_eq_right]
  · rw [stage_exposure_is_calendar_cost _ _ _ _ _ cg df,dates,cost_on_rank_calendar]

theorem calendar_weighted_total {n : ℕ} (s : Finset (Fin n)) (w : Fin n → ℝ) (t : NNReal)
    (g F : ℝ → ℝ) : (∑ i ∈ s,weightedAtRank g F i t w)=
      (∑ i ∈ s,countAtRank i t w*g (clippedFinish i t w))+∑ i ∈ s,negBracketAtRank F i t w := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [weightedAtRank,negBracketAtRank,sub_eq_add_neg]
end GTAll.Clocks
