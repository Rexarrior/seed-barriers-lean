import GTAll.DeadlineGraphPolicy

namespace GTAll.Service
open Finset GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def plannedLabels {n h : ℕ} : CalendarBranch n h → (Fin n ↪ V) → List V
  | .stop _,_ => []
  | .step j _ t,e => e j::plannedLabels t (j.succAboveEmb.trans e)

omit [Fintype V] [LinearOrder V] in
theorem calendar_labels {n h : ℕ} (p : CalendarBranch n h) (e : Fin n ↪ V)
    (d : Fin n → ℝ) (t : ℝ) : (visitCalendar p e d t).map Prod.fst=plannedLabels p e := by
  induction p generalizing t with
  | stop => rfl
  | step j A tail ih => simp [visitCalendar,plannedLabels,ih]

omit [Fintype V] in
private theorem actual_competitors {n : ℕ} (W : Finset V) (e : Fin (n+1) ↪ V) (j : Fin (n+1))
    (active : e j∈W) (all : ∀ v∈W,∃ i,e i=v) :
    (univ.filter (fun i => e (j.succAbove i)∈W)).card+1=W.card := by
  let A := univ.filter (fun i => e (j.succAbove i)∈W)
  let rivals := A.map (j.succAboveEmb.trans e)
  have fresh : e j∉rivals := by
    rintro h
    obtain ⟨i,_,eq⟩ := mem_map.mp h
    exact Fin.succAbove_ne j i (e.injective eq)
  have eq : W=insert (e j) rivals := by
    ext v
    constructor
    · intro mem
      obtain ⟨i,rfl⟩ := all v mem
      by_cases id : i=j
      · exact mem_insert.mpr (Or.inl (congrArg e id))
      · obtain ⟨k,eq⟩ := Fin.exists_succAbove_eq id
        exact mem_insert.mpr (Or.inr (mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,eq ▸ mem⟩,congrArg e eq⟩))
    · intro mem
      rcases mem_insert.mp mem with rfl|inR
      · exact active
      · obtain ⟨k,hk,rfl⟩ := mem_map.mp inR
        exact (mem_filter.mp hk).2
  change A.card+1=W.card
  calc A.card+1 = rivals.card+1 := by simp [rivals]
       _ = (insert (e j) rivals).card := (card_insert_of_not_mem fresh).symm
       _ = W.card := congrArg Finset.card eq.symm

/-- Along an actual winner list, each queue denominator in the conditional
clock law is exactly the number waiting at the physical prefix. Every reached
outside rank counts the immediately completed ordinary bundle. -/
theorem calendar_queues_at_prefixes (M : Model V C) (b : Edges V) {n h : ℕ} (p : CalendarBranch n h)
    (e : Fin n ↪ V) (start guide : State V C) (fits : fitsCalendar M b p e guide)
    (labs : start.history.map Event.vertex=guide.history.map Event.vertex) (seen : start.seen=guide.seen)
    (rank : start.services=guide.services)
    (trace : (bundles M ∅ ∅ b h start).map (fun q => q.source.vertex)=plannedLabels p e) :
    ∀ i : Fin h,p.queues i=(waitingSet M ∅ b
      (((bundles M ∅ ∅ b h start).take i.val).foldl (appendBundle M) start)).card := by
  induction p generalizing start guide with
  | stop => intro i; exact Fin.elim0 i
  | @step n h j A tail ih =>
    obtain ⟨active,cover,rivals,_,_,fits'⟩ := fits
    have wait := waiting_ignores_dates M M ∅ b start guide rfl rfl rfl labs
    cases first : next M ∅ ∅ b start with
    | none => simp [bundles,first,plannedLabels] at trace
    | some q =>
      simp only [bundles,first,List.map_cons,plannedLabels,List.cons.injEq] at trace
      have source := trace.1
      have eq : q=selectedBundle M ∅ b start (e j) q.source.time := by
        unfold next at first
        cases w : winner M ∅ b start with
        | none => simp [w] at first
        | some a =>
          simp [w] at first
          subst q
          simp only at source
          simp [selectedBundle,source]
      have sync := selected_ignores_dates M M.delay M.delay ∅ b start guide (e j) q.source.time 0 labs seen rank
      simp only [withDelay] at sync
      rw [←eq] at sync
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [CalendarBranch.queues,Fin.cons_zero,Fin.val_zero,List.take_zero,List.foldl_nil,wait,rivals]
        exact actual_competitors _ e j active cover
      · simpa only [CalendarBranch.queues,Fin.cons_succ,Fin.val_succ,bundles,first,List.take_succ_cons,List.foldl_cons] using
          ih _ (appendBundle M start q) _ fits' sync.1 sync.2.1 sync.2.2 trace.2 k

end GTAll.Service
