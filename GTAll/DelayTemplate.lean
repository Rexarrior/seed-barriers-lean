import GTAll.ServiceEntryBound
import GTAll.TimeOracle

namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]

structure TimeEvent (V Ω : Type*) where
  vertex : V
  time : Ω → ℝ
  score : ℕ

noncomputable def TimeEvent.evalAt (a : TimeEvent V Ω) (ω : Ω) : Event V := ⟨a.vertex,a.time ω,a.score⟩

structure TimeState (V C Ω : Type*) where
  hist : List (TimeEvent V Ω)
  seen : Finset C
  services : ℕ

noncomputable def TimeState.evalAt (s : TimeState V C Ω) (ω : Ω) : State V C :=
  ⟨s.hist.map (fun a => a.evalAt ω),s.seen,s.services⟩

noncomputable def withDelay (M : Model V C) (d : V → ℝ) : Model V C := {M with delay:=d}

noncomputable def timeParents (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) :=
  (s.hist.filter (fun a => b s(u,a.vertex))).take (M.threshold u)

omit [Fintype V] [DecidableEq C] [MeasurableSpace Ω] in
theorem template_parents (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) (ω : Ω) :
    parents M.threshold b (s.evalAt ω).history u=(timeParents M s b u).map (fun a => a.evalAt ω) := by
  simp [parents,timeParents,TimeState.evalAt,List.filter_map,List.map_take,Function.comp_def,TimeEvent.evalAt]

noncomputable def templateScore (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) :=
  if u∈M.seed then 0 else M.threshold u+((timeParents M s b u).map TimeEvent.score).sum

omit [Fintype V] [DecidableEq C] [MeasurableSpace Ω] in
theorem template_score (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) (ω : Ω) :
    score M.seed M.threshold b (s.evalAt ω).history u=templateScore M s b u := by
  simp [score,templateScore,template_parents,List.map_map,Function.comp_def,TimeEvent.evalAt]

noncomputable def templateBirth (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) : Option (Ω→ℝ) :=
  if u∈M.seed then some (fun _ => 0) else
    let P := timeParents M s b u
    if P.length=M.threshold u then P.getLast?.map TimeEvent.time else none

omit [Fintype V] [DecidableEq C] [MeasurableSpace Ω] in
theorem template_birth (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) (ω : Ω) :
    birth M.seed M.threshold b (s.evalAt ω).history u=(templateBirth M s b u).map (fun f => f ω) := by
  by_cases seed : u∈M.seed
  · simp [birth,templateBirth,seed]
  · simp [birth,templateBirth,seed,template_parents,List.getLast?_map,Option.map_map,Function.comp_def,TimeEvent.evalAt]
    split <;> cases (timeParents M s b u).getLast? <;> rfl

noncomputable def templateProposal (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (u : V) : Option (Ω→ℝ) :=
  if u∈M.slow ∧ u∉s.hist.map TimeEvent.vertex then
    (templateBirth M s b u).map (fun f ω => f ω+d u ω)
  else none

omit [Fintype V] [DecidableEq C] [MeasurableSpace Ω] in
theorem template_proposal (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (u : V) (ω : Ω) :
    proposal M.slow M.seed ∅ M.threshold (fun v => d v ω) b (s.evalAt ω).history u =
      (templateProposal M d s b u).map (fun f => toLex (f ω,u)) := by
  have labels : (s.evalAt ω).history.map Event.vertex=s.hist.map TimeEvent.vertex := by
    simp [TimeState.evalAt,TimeEvent.evalAt,List.map_map,Function.comp_def]
  unfold proposal templateProposal
  simp only [show u∉(∅ : Finset V) by simp,not_false_eq_true,true_and,labels]
  by_cases ok : u∈M.slow ∧ u∉s.hist.map TimeEvent.vertex
  · simp only [if_pos ok,template_birth,Option.map_map,Function.comp_def]
  · rw [if_neg ok,if_neg ok]; rfl

omit [Fintype V] [DecidableEq C] in
theorem proposal_measurable (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V) (u : V)
    (dates : ∀ a∈s.hist,Measurable a.time) (delays : ∀ v,Measurable (d v)) {f : Ω → ℝ}
    (slot : templateProposal M d s b u=some f) : Measurable f := by
  unfold templateProposal at slot
  split at slot
  · obtain ⟨g,born,eq⟩ := Option.map_eq_some'.mp slot
    subst f
    apply Measurable.add _ (delays u)
    unfold templateBirth at born
    split at born
    · obtain rfl := Option.some.inj born
      exact measurable_const
    · dsimp only at born
      split at born
      · obtain ⟨a,last,eq⟩ := Option.map_eq_some'.mp born
        have mem : a∈timeParents M s b u := by
          obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
          simp [eq]
        exact eq ▸ dates a (List.mem_filter.mp (List.mem_of_mem_take mem)).1
      · contradiction
  · contradiction

noncomputable def templateAppend (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) (f : Ω→ℝ) : TimeState V C Ω :=
  let a := templateScore M s b u
  let hits := contacts M.component u b ∅ M.scan s.seen
  ⟨s.hist ++ ⟨u,f,a⟩ :: hits.flatMap (fun z => (M.walk z.1 z.2).map (fun v => ⟨v,f,a+1⟩)),
    s.seen ∪ (hits.map Prod.fst).toFinset,s.services+1⟩

omit [Fintype V] in
theorem template_dates_step (M : Model V C) (s : TimeState V C Ω) (b : Edges V) (u : V) (f : Ω→ℝ)
    (dates : ∀ a∈s.hist,Measurable a.time) (date : Measurable f) :
    ∀ a∈(templateAppend M s b u f).hist,Measurable a.time := by
  intro a ha
  rcases List.mem_append.mp ha with old | now
  · exact dates _ old
  rcases List.mem_cons.mp now with rfl | inside
  · exact date
  obtain ⟨z,_,hv⟩ := List.mem_flatMap.mp inside
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
  exact date

end GTAll.Service
