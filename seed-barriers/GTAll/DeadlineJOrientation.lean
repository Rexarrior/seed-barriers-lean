import GTAll.DeadlineDirectedQueries
import GTAll.DeadlineBirthBeforeRead

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] [DecidableEq C] in
private theorem prior_birth_at_rank (M : Model V C) (b : Edges V) (H : List (Event V))
    (prior : bornBeforeSending M b H) (v : V) (slow : v∈M.slow) (i : ℕ)
    (lt : i<H.length) (reached : (H.map Event.vertex).idxOf v ≤ i) :
    (birth M.seed M.threshold b (H.take i) v).isSome=true := by
  let L := H.map Event.vertex
  let j := L.idxOf v
  have room : j<H.length := reached.trans_lt lt
  have atj : H[j].vertex=v := by
    have pj : j<L.length := by simpa [L] using room
    have eq := List.getElem_idxOf pj
    change (H.map Event.vertex)[j]=v at eq
    simpa only [List.getElem_map] using eq
  have earlier := prior j room (atj ▸ slow)
  rw [atj] at earlier
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp earlier
  obtain ⟨tail,eq⟩ := (List.take_prefix_take_left (l:=H) reached)
  rw [←eq,persist_birth M.seed M.threshold b _ tail v h]
  rfl

/-- A genuine scientific J read is strictly forward in the original service
order. A slow target can never be read at or after its own service, including
the possible self-coordinate. Unserved targets receive the terminal rank. -/
theorem actual_J_query_forward (M : Model V C) (pos : ∀ v∈M.slow,0<M.threshold v)
    (b : Edges V) (f n : ℕ) (s : State V C) (fill : PhysicalCell V f n → Bool)
    (prior : bornBeforeSending M b (lastTraceState M b f s).history)
    (unique : ((lastTraceState M b f s).history.map Event.vertex).Nodup)
    (v : V) (i : Fin n) (u t : V) (query : actualQueries M b f n s fill (.inr (v,i))=some (u,t)) :
    let L := (lastTraceState M b f s).history.map Event.vertex
    L.idxOf u<L.idxOf t := by
  let H := (lastTraceState M b f s).history
  let L := H.map Event.vertex
  obtain ⟨rfl,idx,slow,nonseed,short⟩ := J_query_spec M _ _ _ _ v i u t query
  obtain ⟨lt,read⟩ := List.getElem?_eq_some_iff.mp idx
  change i.val<L.length at lt
  change L[i.val]=u at read
  have address : L.idxOf u=i.val := read ▸ List.idxOf_getElem unique i.val lt
  change L.idxOf u<L.idxOf v
  rw [address]
  by_contra already
  have inside : i.val<H.length := by simpa [L] using lt
  have born := prior_birth_at_rank M b H prior v slow i.val inside (Nat.le_of_not_gt already)
  let P := H.take i.val
  have len : P.length=i.val := by simp [P,min_eq_left inside.le]
  let after (w : V) (j : Fin n) := fill (.inr (w,j))
  let pad := jPrivate fill H
  have crossing := (completed_birth_iff M.seed M.threshold b P v nonseed (pos v slow) (pad v)).mp born
  have marks := physical_marks_on_prefix M b P H (List.take_prefix _ _) (len.trans_le i.isLt.le) pad after v
  rw [marks] at crossing
  have eq : List.ofFn (fun k : Fin P.length =>
        physicalJTape M b H pad after v (k.castLE (len.trans_le i.isLt.le)))=
      List.ofFn (fun k : Fin i.val => physicalWord M b f n s fill (.inr (v,k.castLE i.isLt.le))) := by
    apply List.ext_getElem
    · simpa using len
    · intros; simp [physicalWord,slow,nonseed,pad,after,H]
  rw [eq] at crossing
  exact (Nat.not_lt_of_ge crossing short)

end GTAll.Service
