import GTAll.DeadlineRecoveredBirth

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [LinearOrder V]

private theorem marks_length {α : Type*} (r : ℕ) (hit pad : α → Bool) (l : List α) (s : ℕ) :
    (completeTarget r hit pad s l).length=l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih => simp [completeTarget,ih]

/-- Restricting one physical completed tape to a reached prefix returns precisely
its chronological marks, with ordinary component vertices in their fixed service order. -/
theorem physical_marks_on_prefix (M : Model V C) (b : Edges V) (P H : List (Event V))
    (pref : P<+:H) {n : ℕ} (room : P.length≤n) (pad : V → Event V → Bool)
    (post : V → Fin n → Bool) (v : V) :
    completeTarget (M.threshold v) (fun e => b s(v,e.vertex)) (pad v) 0 P =
      List.ofFn (fun i : Fin P.length => physicalJTape M b H pad post v (i.castLE room)) := by
  let row (L : List (Event V)) := completeTarget (M.threshold v) (fun e => b s(v,e.vertex)) (pad v) 0 L
  have sub : row P=(row H).take P.length := by
    obtain ⟨t,rfl⟩ := pref
    simpa [row] using take_completed_marks (M.threshold v) (fun e : Event V => b s(v,e.vertex))
      (pad v) (P++t) 0 P.length
  apply List.ext_getElem
  · simp [marks_length]
  · intro i hi hj
    have pin : i<P.length := by simpa only [marks_length] using hi
    have all : i<(row H).length := by simpa [row,marks_length] using pin.trans_le pref.length_le
    have read := congrArg (fun l : List Bool => l[i]?) sub
    change (row P)[i]? = ((row H).take P.length)[i]? at read
    rw [List.getElem?_take_of_lt pin,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem all] at read
    rw [List.getElem_ofFn]
    change (row P)[i]=((row H)[i]?).getD _
    simpa [List.getElem?_eq_getElem all] using Option.some.inj read

/-- A slow nonseed's birth time in two original graphs agrees at synchronized
prefixes whenever its complete rank-indexed tape agrees. -/
theorem birth_from_physical_tape (M : Model V C) (b b' : Edges V)
    (P H Q K : List (Event V)) (pH : P<+:H) (qK : Q<+:K)
    {n : ℕ} (room : P.length≤n) (dates : P.map Event.time=Q.map Event.time)
    (pad pad' : V → Event V → Bool) (post post' : V → Fin n → Bool)
    (v : V) (pos : 0<M.threshold v)
    (same : physicalJTape M b H pad post v=physicalJTape M b' K pad' post' v) :
    birth M.seed M.threshold b P v=birth M.seed M.threshold b' Q v := by
  have len : P.length=Q.length := by simpa using congrArg List.length dates
  have room' : Q.length≤n := len ▸ room
  have marks := physical_marks_on_prefix M b P H pH room pad post v
  rw [same] at marks
  have marks' := physical_marks_on_prefix M b' Q K qK room' pad' post' v
  have rows : completeTarget (M.threshold v) (fun e => b s(v,e.vertex)) (pad v) 0 P=
      completeTarget (M.threshold v) (fun e => b' s(v,e.vertex)) (pad' v) 0 Q := by
    rw [marks,marks']
    apply List.ext_getElem
    · simpa using len
    · intros; simp
  simpa [List.take_of_length_le len.ge] using birth_from_completed_marks M.seed M.threshold v pos
    b b' P Q (pad v) (pad' v) dates rows P.length

end GTAll.Service
