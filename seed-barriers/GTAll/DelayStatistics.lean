import GTAll.MeasurableWinner
import GTAll.ComponentTime

namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Revealment
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem next_from_template (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V)
    (t : ℝ) (u : V) (ω : Ω) (selected : ω∈Selected M d s b t u) :
    let A := through (withDelay M (fun z => d z ω)) t
    let f := slotTime M d s b u
    ∃ q,next A ∅ ∅ b (s.evalAt ω)=some q ∧ appendBundle A (s.evalAt ω) q=(templateAppend M s b u f).evalAt ω := by
  let A := through (withDelay M (fun z => d z ω)) t
  let f := slotTime M d s b u
  obtain ⟨w,win,eq⟩ := selected
  have mem : w∈calendar M.slow M.seed ∅ M.threshold (fun z => d z ω) b (s.evalAt ω).history := by
    unfold winner at win
    split at win
    · have initialWinner := (Option.filter_eq_some.mp win).1
      unfold GTAll.Service.first at initialWinner
      split at initialWinner
      · rename_i hn
        exact Option.some.inj initialWinner ▸ min'_mem _ hn
      · contradiction
    · contradiction
  rw [calendar_on_template] at mem
  obtain ⟨v,_,inSlot⟩ := mem_image.mp mem
  have vu : v=u := (congrArg (fun a : Slot V => (ofLex a).2) inSlot).trans eq
  subst v
  let q : Bundle V C := ⟨⟨u,f ω,templateScore M s b u⟩,contacts M.component u b ∅ M.scan s.seen⟩
  refine ⟨q,?_,?_⟩
  · change winner A ∅ b (s.evalAt ω)=some w at win
    change next A ∅ ∅ b (s.evalAt ω)=some q
    rw [next,win]
    simp [←inSlot,q,f,A,through,withDelay,template_score]
    rfl
  · simp [appendBundle,templateAppend,TimeState.evalAt,TimeEvent.evalAt,expand,q,f,A,through,withDelay,List.map_flatMap,
      List.map_map,Function.comp_def]

/-- A real observation of the final used labels, entered components and service
    count is a measurable function of arbitrary jointly measurable numerical
    delays. This follows by decomposing the true scheduler into its finitely
    many possible next source labels at each step. -/
theorem measurable_template_final (M : Model V C) (d : V → Ω → ℝ) (delays : ∀ v,Measurable (d v))
    (b : Edges V) (t : ℝ) (f : ℕ) (s : TimeState V C Ω) (dates : ∀ a∈s.hist,Measurable a.time)
    (F : Finset V → Finset C → ℕ → ℝ) :
    Measurable (fun ω =>
      let A := through (withDelay M (fun u => d u ω)) t
      let final := (bundles A ∅ ∅ b f (s.evalAt ω)).foldl (appendBundle A) (s.evalAt ω)
      F (labels final.history) final.seen final.services) := by
  let obs (s : State V C) := F (labels s.history) s.seen s.services
  let A (ω : Ω) := through (withDelay M (fun u => d u ω)) t
  let eval (f : ℕ) (s : TimeState V C Ω) (ω : Ω) :=
    obs ((bundles (A ω) ∅ ∅ b f (s.evalAt ω)).foldl (appendBundle (A ω)) (s.evalAt ω))
  change Measurable (eval f s)
  induction f generalizing s with
  | zero =>
    simp [eval,bundles,obs,labels,TimeState.evalAt,TimeEvent.evalAt,List.map_map,Function.comp_def]
  | succ f ih =>
    let base := F (s.hist.map TimeEvent.vertex).toFinset s.seen s.services
    let branch (u : V) := templateAppend M s b u (slotTime M d s b u)
    let choice (u : V) := Selected M d s b t u
    let term (u : V) := (choice u).indicator (fun ω => eval f (branch u) ω-base)
    have mt (u : V) : Measurable (term u) :=
      ((ih (branch u) (template_dates_step M s b u _ dates (slotTime_measurable M d s b u dates delays))).sub measurable_const).indicator
        (measurable_selected M d s b t dates delays u)
    have repr (ω : Ω) : eval (f+1) s ω=base+∑ u,term u ω := by
      cases win : winner (A ω) ∅ b (s.evalAt ω) with
      | none =>
        have empty (u : V) : ω∉choice u := by rintro ⟨w,hw,_⟩; rw [win] at hw; contradiction
        have zero : ∀ u,term u ω=0 := fun u => Set.indicator_of_not_mem (empty u) _
        have stop : next (A ω) ∅ ∅ b (s.evalAt ω)=none := by simp [next,win]
        simp only [eval,bundles,stop,List.foldl_nil,zero,sum_const_zero,add_zero]
        simp [obs,labels,TimeState.evalAt,TimeEvent.evalAt,List.map_map,Function.comp_def,base]
      | some w =>
        let u := (ofLex w).2
        have yes : ω∈choice u := ⟨w,win,rfl⟩
        have none (v : V) (ne : v≠u) : ω∉choice v := by
          rintro ⟨z,hz,id⟩
          have eq := Option.some.inj (hz.symm.trans win)
          exact ne (id.symm.trans (congrArg (fun a : Slot V => (ofLex a).2) eq))
        obtain ⟨q,take,append⟩ := next_from_template M d s b t u ω yes
        have single : (∑ v,term v ω)=term u ω :=
          sum_eq_single u (fun v _ ne => Set.indicator_of_not_mem (none v ne) _) (fun h => (h (mem_univ u)).elim)
        rw [single,show term u ω=eval f (branch u) ω-base from Set.indicator_of_mem yes _]
        change next (A ω) ∅ ∅ b (s.evalAt ω)=some q at take
        change appendBundle (A ω) (s.evalAt ω) q=(branch u).evalAt ω at append
        simp only [eval,bundles,take,List.foldl_cons,append]
        ring
    rw [show eval (f+1) s=fun ω => base+∑ u,term u ω from funext repr]
    exact measurable_const.add (Finset.measurable_sum _ (fun u _ => mt u))

noncomputable def initialTemplate (order : List (C × V)) (B : Finset C) : TimeState V C Ω :=
  let o := order.filter (fun a => decide (a.1∉B))
  ⟨o.map (fun a => ⟨a.2,(fun _ => 0),0⟩),(o.map Prod.fst).toFinset,0⟩

theorem measurable_full_observation (M : Model V C) (d : V → Ω → ℝ) (delays : ∀ v,Measurable (d v))
    (order : List (C × V)) (b : Edges V) (t : ℝ) (F : Finset V → Finset C → ℕ → ℝ) :
    Measurable (fun ω =>
      let st := fullState (withDelay M (fun u => d u ω)) order b t
      F (labels st.history) st.seen st.services) := by
  let N := Fintype.card V
  let s : TimeState V C Ω := initialTemplate order ∅
  have dates : ∀ a∈s.hist,Measurable a.time := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact measurable_const
  have start ω : s.evalAt ω=initial order ∅ := by simp [s,initialTemplate,initial,TimeState.evalAt,TimeEvent.evalAt,List.map_map,Function.comp_def]
  simpa [fullState,withCaps,withDelay,through,start,N] using
    measurable_template_final (withCaps M N (N+1)) d delays b t (N+1) s dates F

end GTAll.Service
