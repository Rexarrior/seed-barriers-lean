import GTAll.ServiceBirthTime

namespace GTAll.Quenched
open Finset GTAll.Service

/-- A completed target column follows genuine transmissions up to its
    threshold crossing and takes independent padding after that time.
    The deterministic identity below holds for all padding values. -/
def completeTarget {α : Type*} (r : ℕ) (hit pad : α → Bool) (s : ℕ) : List α → List Bool
  | [] => []
  | e::t => (if s<r then hit e else pad e) ::
      completeTarget r hit pad (s+if hit e then 1 else 0) t

theorem capped_completed_target {α : Type*} (r : ℕ) (hit pad : α → Bool) (s : ℕ) (l : List α) :
    min r (s+((completeTarget r hit pad s l).filter id).length)=
      min r (s+(l.filter hit).length) := by
  induction l generalizing s with
  | nil => simp [completeTarget]
  | cons e t ih =>
    by_cases active : s<r
    · cases found : hit e with
      | false => simpa [completeTarget,active,found] using ih s
      | true =>
        have step := ih (s+1)
        simp [completeTarget,active,found,List.filter_cons]
        omega
    · dsimp only [completeTarget]
      omega

variable {V : Type*} [LinearOrder V]

/-- At every partial history actual threshold birth is equivalent to
    crossing in the completed row against the scheduled original
    undirected edges, regardless of the postbirth padding. -/
theorem completed_birth_iff (S : Finset V) (r : V → ℕ) (b : Edges V)
    (H : List (Event V)) (v : V) (nonseed : v∉S) (pos : 0<r v) (pad : Event V → Bool) :
    (birth S r b H v).isSome=true ↔ r v≤((completeTarget (r v) (fun e => b s(v,e.vertex)) pad 0 H).filter id).length := by
  let hit (e : Event V) := b s(v,e.vertex)
  let P := parents r b H v
  have cap := capped_completed_target (r v) hit pad 0 H
  simp only [Nat.zero_add] at cap
  have length : P.length=min (r v) (H.filter hit).length := List.length_take
  change (birth S r b H v).isSome=true ↔ r v≤((completeTarget (r v) hit pad 0 H).filter id).length
  by_cases enough : r v≤(H.filter hit).length
  · have full : P.length=r v := length.trans (min_eq_left enough)
    have someLast : P.getLast?≠none := by
      intro no
      rw [List.getLast?_eq_none_iff.mp no] at full
      simp only [List.length_nil] at full; omega
    have got : (birth S r b H v).isSome=true := by
      change (if v∈S then some 0 else if P.length=r v then P.getLast?.map Event.time else none).isSome=true
      rw [if_neg nonseed,if_pos full]
      cases last : P.getLast? with
      | none => contradiction
      | some e => rfl
    have reached : r v≤((completeTarget (r v) hit pad 0 H).filter id).length := by omega
    exact ⟨fun _ => reached,fun _ => got⟩
  · have short : P.length≠r v := by omega
    simp only [birth,if_neg nonseed,show (parents r b H v).length≠r v from short,if_false,
      Option.isSome_none,Bool.false_eq_true,false_iff]
    omega

end GTAll.Quenched
