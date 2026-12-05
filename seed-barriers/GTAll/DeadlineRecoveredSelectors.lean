import GTAll.DeadlineRecoveredPrefix

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [LinearOrder V]

private theorem completed_append {α : Type*} (r : ℕ) (hit pad : α → Bool) (A B : List α) (s : ℕ) :
    completeTarget r hit pad s (A++B)=completeTarget r hit pad s A++
      completeTarget r hit pad (s+(A.filter hit).length) B := by
  induction A generalizing s with
  | nil => simp [completeTarget]
  | cons a t ih =>
    cases h : hit a <;> simp [completeTarget,ih,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- The switch from a scientific mark to a private bit is readable from the
already completed word, even when arbitrary padding adds later successes. -/
theorem mark_at_append (r : ℕ) {α : Type*} (hit pad : α → Bool) (P : List α) (v : α) (T : List α) :
    (completeTarget r hit pad 0 (P++v::T))[P.length]? =
      some (if ((completeTarget r hit pad 0 P).filter id).length<r then hit v else pad v) := by
  have len (X : List α) (s : ℕ) : (completeTarget r hit pad s X).length=X.length := by
    induction X generalizing s with
    | nil => rfl
    | cons a t ih => simp [completeTarget,ih]
  have cap := capped_completed_target r hit pad 0 P
  simp only [Nat.zero_add] at cap
  have iff : ((completeTarget r hit pad 0 P).filter id).length<r ↔ (P.filter hit).length<r := by omega
  rw [completed_append,List.getElem?_append_right (by simp [len])]
  simp [len,completeTarget,iff]

/-- At individual service rank i of the original graph the J address bit is the
edge from that service iff the preceding completed prefix is below threshold.
Otherwise it is exactly the private filler selected for that service. -/
theorem physical_mark_address_read (M : Model V C) (b : Edges V) (P T : List (Event V))
    (e : Event V) (v : V) {n : ℕ} (inside : P.length<n) (pad : V → Event V → Bool)
    (after : V → Fin n → Bool) :
    let H := P++e::T
    let J := physicalJTape M b H pad after v
    let pre := List.ofFn (fun i : Fin P.length => J (i.castLE inside.le))
    J ⟨P.length,inside⟩ =
      if (pre.filter id).length<M.threshold v then b s(v,e.vertex) else pad v e := by
  let H := P++e::T
  have rows := physical_marks_on_prefix M b P H (List.prefix_append _ _) inside.le pad after v
  dsimp only
  rw [←rows]
  change ((completeTarget (M.threshold v) (fun e => b s(v,e.vertex)) (pad v) 0 H)[P.length]?).getD _=_
  rw [show H=P++e::T from rfl,mark_at_append]
  rfl

end GTAll.Service
