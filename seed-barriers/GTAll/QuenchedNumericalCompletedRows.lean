import GTAll.DelayStatistics
import GTAll.DeadlinePhysicalRows
namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem next_with_source (M : Model V C) (d : V → Ω → ℝ) (s : TimeState V C Ω) (b : Edges V)
    (t : ℝ) (u : V) (ω : Ω) (selected : ω∈Selected M d s b t u) :
    let A := through (withDelay M (fun z => d z ω)) t
    let f := slotTime M d s b u
    ∃ q,next A ∅ ∅ b (s.evalAt ω)=some q ∧ q.source.vertex=u ∧ appendBundle A (s.evalAt ω) q=(templateAppend M s b u f).evalAt ω := by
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
  refine ⟨q,?_,rfl,?_⟩
  · change winner A ∅ b (s.evalAt ω)=some w at win
    change next A ∅ ∅ b (s.evalAt ω)=some q
    rw [next,win]
    simp [←inSlot,q,f,A,through,withDelay,template_score]
    rfl
  · simp [appendBundle,templateAppend,TimeState.evalAt,TimeEvent.evalAt,expand,q,f,A,through,withDelay,List.map_flatMap,
      List.map_map,Function.comp_def]


/-- For fixed original graph and fixed filler, every real observation of
the completed row list is measurable in the numerical vertex durations. -/
theorem numerical_completed_rows_measurable (M : Model V C) (d : V → Ω → ℝ)
    (md : ∀ v,Measurable (d v)) (b : Edges V) (τ : ℝ) (f : ℕ) (pad : ℕ → V → Bool)
    (s : TimeState V C Ω) (dates : ∀ e∈s.hist,Measurable e.time) (F : List (V → Bool) → ℝ) :
    Measurable (fun ω => F (physicalUColumns (through (withDelay M (fun v => d v ω)) τ) b pad f (s.evalAt ω))) := by
  let A ω := through (withDelay M (fun v => d v ω)) τ
  let rows f (s : TimeState V C Ω) ω := physicalUColumns (A ω) b pad f (s.evalAt ω)
  change Measurable (fun ω => F (rows f s ω))
  induction f generalizing s F with
  | zero => simpa only [rows,physicalUColumns] using (measurable_const : Measurable (fun _ : Ω => F []))
  | succ f ih =>
    let branch u := templateAppend M s b u (slotTime M d s b u)
    let row (u v : V) := match M.component v with
      | none => pad s.services v
      | some c => if c∈s.seen then pad s.services v else b s(u,v)
    let value u ω := F (row u :: rows f (branch u) ω)
    let term u := (Selected M d s b τ u).indicator (fun ω => value u ω-F [])
    have measurableTerm u : Measurable (term u) :=
      ((ih (branch u) (template_dates_step M s b u _ dates (slotTime_measurable M d s b u dates md))
        (fun L => F (row u::L))).sub_const _).indicator (measurable_selected M d s b τ dates md u)
    have id (ω : Ω) : F (rows (f+1) s ω)=F []+∑ u,term u ω := by
      cases win : winner (A ω) ∅ b (s.evalAt ω) with
      | none =>
        have out (u : V) : ω∉Selected M d s b τ u := by rintro ⟨v,h,_⟩; rw [win] at h; contradiction
        have stop : next (A ω) ∅ ∅ b (s.evalAt ω)=none := by simp [next,win]
        simp [rows,physicalUColumns,stop,term,Set.indicator_of_not_mem,out]
      | some w =>
        let u := (ofLex w).2
        have yes : ω∈Selected M d s b τ u := ⟨w,win,rfl⟩
        have out (v : V) (ne : v≠u) : ω∉Selected M d s b τ v := by
          rintro ⟨z,h,e⟩
          exact ne (e.symm.trans (congrArg (fun a : Slot V => (ofLex a).2) (Option.some.inj (h.symm.trans win))))
        obtain ⟨q,step,source,after⟩ := next_with_source M d s b τ u ω yes
        change next (A ω) ∅ ∅ b (s.evalAt ω)=some q at step
        change appendBundle (A ω) (s.evalAt ω) q=(branch u).evalAt ω at after
        have actual : physicalUColumn (A ω) b pad (s.evalAt ω) q=row u := by
          funext v; simp only [physicalUColumn,A,through,withDelay,TimeState.evalAt,source,row]
          cases M.component v <;> rfl
        rw [sum_eq_single u (fun v _ ne => Set.indicator_of_not_mem (out v ne) _) (fun h => (h (mem_univ u)).elim)]
        change _=F []+(Selected M d s b τ u).indicator _ ω
        rw [Set.indicator_of_mem yes]
        simp only [rows,physicalUColumns,step,after,actual,value]
        ring
    rw [show (fun ω => F (rows (f+1) s ω))=(fun ω => F []+∑ u,term u ω) from funext id]
    exact measurable_const.add (Finset.measurable_sum _ (fun u _ => measurableTerm u))

/-- The graph-word reference at its deterministic anchor is measurable
in the delays for every fixed graph and auxiliary completion. -/
theorem numerical_completed_column_observation [Fintype C] (M : Model V C) (d : V → Ω → ℝ)
    (md : ∀ i,Measurable (d i)) (order : List (C×V)) (b : Edges V) (τ : ℝ) (f : ℕ)
    (fill : PhysicalCell V f (Fintype.card V) → Bool)
    (F : (∀ c,Bits (Fin f × Fin (members M c).card)) → ℝ) :
    Measurable (fun ω => F (wordColumns M (physicalWord (through (withDelay M (fun v => d v ω)) τ) b f
      (Fintype.card V) (initial order ∅) fill))) := by
  let s : TimeState V C Ω := initialTemplate order ∅
  have dates : ∀ a∈s.hist,Measurable a.time := by
    intro a ha; obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; exact measurable_const
  have start ω : s.evalAt ω=initial order ∅ := by
    simp [s,initialTemplate,initial,TimeState.evalAt,TimeEvent.evalAt,List.map_map,Function.comp_def]
  have meas := numerical_completed_rows_measurable M d md b τ f (uPrivate fill) s dates
    (fun rows => F (physicalUTape M f rows (fun i => uPrivate fill i.val)))
  simp only [start] at meas
  exact meas
end GTAll.Service
