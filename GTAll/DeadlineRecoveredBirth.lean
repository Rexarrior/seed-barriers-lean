import GTAll.DeadlinePhysicalMarkTape

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V : Type*} [LinearOrder V]

theorem take_completed_marks {α : Type*} (r : ℕ) (hit pad : α → Bool) (l : List α) (s k : ℕ) :
    completeTarget r hit pad s (l.take k)=(completeTarget r hit pad s l).take k := by
  induction l generalizing s k with
  | nil => simp [completeTarget]
  | cons a t ih => cases k <;> simp [completeTarget,ih]

/-- The numerical birth date at every prefix is determined by the completed target
row and the ordered event dates. Parent scores and unused postbirth bits can vary. -/
theorem birth_from_completed_marks (S : Finset V) (r : V → ℕ) (v : V) (pos : 0<r v)
    (b b' : Edges V) (H K : List (Event V)) (pad pad' : Event V → Bool)
    (dates : H.map Event.time=K.map Event.time)
    (bits : completeTarget (r v) (fun e => b s(v,e.vertex)) pad 0 H=
      completeTarget (r v) (fun e => b' s(v,e.vertex)) pad' 0 K)
    (k : ℕ) : birth S r b (H.take k) v=birth S r b' (K.take k) v := by
  by_cases seed : v∈S
  · simp [birth,seed]
  have length : H.length=K.length := by simpa using congrArg List.length dates
  have born (i : ℕ) : (birth S r b (H.take i) v).isSome=true ↔
      (birth S r b' (K.take i) v).isSome=true := by
    rw [completed_birth_iff S r b _ v seed pos pad,completed_birth_iff S r b' _ v seed pos pad',
      take_completed_marks,take_completed_marks,bits]
  induction k with
  | zero => simp [birth,parents]
  | succ k ih =>
    by_cases room : k<H.length
    · have room' : k<K.length := by omega
      have date : H[k].time=K[k].time := by
        have eq := congrArg (fun l : List ℝ => l[k]?) dates
        simpa [List.getElem?_map,List.getElem?_eq_getElem room,List.getElem?_eq_getElem room'] using eq
      have crossed := born (k+1)
      rw [List.take_succ_eq_append_getElem room,List.take_succ_eq_append_getElem room'] at crossed ⊢
      cases was : birth S r b (H.take k) v with
      | some t =>
        have other := ih.symm.trans was
        rw [persist_birth S r b _ _ v was,persist_birth S r b' _ _ v other]
      | none =>
        have other := ih.symm.trans was
        cases a : birth S r b (H.take k++[H[k]]) v <;>
          cases a' : birth S r b' (K.take k++[K[k]]) v <;> simp_all only [Option.isSome_none,
            Option.isSome_some,Bool.false_eq_true,not_true_eq_false,iff_false,iff_true,Option.some.injEq]
        rename_i t t'
        have left := newly_born_at_bundle S r b _ [H[k]] v H[k].time t
          (by intro e he; simpa using congrArg Event.time (List.mem_singleton.mp he)) was a
        have right := newly_born_at_bundle S r b' _ [K[k]] v K[k].time t'
          (by intro e he; simpa using congrArg Event.time (List.mem_singleton.mp he)) other a'
        exact left.trans (date.trans right.symm)
    · have a : H.length≤k := by omega
      have a' : K.length≤k := by omega
      simpa [List.take_of_length_le a,List.take_of_length_le a',
        List.take_of_length_le (Nat.le_succ_of_le a),List.take_of_length_le (Nat.le_succ_of_le a')] using ih

end GTAll.Service
