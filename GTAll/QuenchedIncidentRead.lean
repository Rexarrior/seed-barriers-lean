import GTAll.ServiceCoordinates
namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] [LinearOrder V] [DecidableEq C] in
private theorem parent_rows_agree (r : V → ℕ) (H : List (Event V)) (x y : Edges V)
    (same : ∀ v∈H,∀ u,x s(u,v.vertex)=y s(u,v.vertex)) (u : V) :
    parents r x H u=parents r y H u := by
  unfold parents
  congr 1
  exact List.filter_congr (fun v hv => same v hv u)

omit [DecidableEq C] in
/-- Reading edges incident with the already served vertices determines the
actual next service time, including the decision that no service is due. -/
theorem winner_from_served_rows (M : Model V C) (T : Finset V) (s : State V C) (x y : Edges V)
    (same : ∀ v∈s.history,∀ u,x s(u,v.vertex)=y s(u,v.vertex)) :
    winner M T x s=winner M T y s := by
  have cal : calendar M.slow M.seed T M.threshold M.delay x s.history =
      calendar M.slow M.seed T M.threshold M.delay y s.history := by
    unfold calendar
    apply biUnion_congr rfl
    intro u _
    simp only [proposal,birth,parent_rows_agree M.threshold s.history x y same u]
  simp only [winner,cal]

omit [Fintype V] [LinearOrder V] in
private theorem contacts_from_source_row (component : V → Option C) (u : V) (x y : Edges V)
    (same : ∀ v,x s(u,v)=y s(u,v)) (blocked : Finset C) (l : List V) (seen : Finset C) :
    contacts component u x blocked l seen=contacts component u y blocked l seen := by
  induction l generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    cases h : component v with
    | none => simpa only [contacts,h] using ih seen
    | some c => simp only [contacts,h,same v]; split <;> simp only [ih]

/-- Once the physical winner has been selected, its single outgoing row
suffices to recover its score and every newly entered component in order. -/
theorem next_from_source_and_served_rows (M : Model V C) (T : Finset V) (blocked : Finset C)
    (s : State V C) (x y : Edges V)
    (served : ∀ v∈s.history,∀ u,x s(u,v.vertex)=y s(u,v.vertex))
    (source : ∀ w,winner M T x s=some w → ∀ v,x s((ofLex w).2,v)=y s((ofLex w).2,v)) :
    next M T blocked x s=next M T blocked y s := by
  have win := winner_from_served_rows M T s x y served
  unfold next
  rw [←win]
  cases h : winner M T x s with
  | none => rfl
  | some w =>
    simp only [Option.map,score,parent_rows_agree M.threshold s.history x y served,
      contacts_from_source_row M.component (ofLex w).2 x y (source w h)]
end GTAll.Service
