import GTAll.AdaptiveTrace
import GTAll.EarlyTransfer
import GTAll.PairingOutput

namespace GTAll.Enumeration
open Finset GTAll.Pairing GTAll.ClockQueue GTAll.Clocks
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype V] [DecidableEq V]

def historyMarks (owner : E → V) (R : V → ℕ) (s : Finset V) : List (E × E) → Finset E
  | [] => ∅
  | e::h => addMark owner R s (historyMarks owner R s h) e.1 e.2

noncomputable def physicalRule (owner : E → V) (R : V → ℕ) (s : Finset V) : ReserveRule E :=
  fun h => reserveEnd owner R s (historyMarks owner R s h)

theorem reveal_schedule (owner : E → V) (R : V → ℕ) (s : Finset V) (f : Perfect E)
    (k : ℕ) (h : List (E × E)) (S : Finset E) (l : List E) (hl : l∈orders S) (len : l.length=2*k)
    (agrees : ∀ e∈schedule (reserveEnd owner R s) (addMark owner R s) k (historyMarks owner R s h) l,f.val e.1=e.2) :
    (reveal (physicalRule owner R s) f k h S).reverse=
      h.reverse++schedule (reserveEnd owner R s) (addMark owner R s) k (historyMarks owner R s h) l := by
  induction k generalizing h S l with
  | zero => simp [reveal,schedule]
  | succ k ih =>
    let r := physicalRule owner R s h S
    have eq : reserveEnd owner R s (historyMarks owner R s h) l.toFinset=r := by rw [(mem_orders.mp hl).2]; rfl
    have hn : S.Nonempty := by
      obtain ⟨nd,base⟩ := mem_orders.mp hl
      apply card_pos.mp
      rw [←base,List.toFinset_card_of_nodup nd]; omega
    have hr : r∈S := reserve_valid owner R s _ _ hn
    have er := erase_order hl r
    have size := List.length_erase_of_mem (show r∈l by rw [←List.mem_toFinset,(mem_orders.mp hl).2]; exact hr)
    cases line : l.erase r with
    | nil => rw [line] at size; simp at size; omega
    | cons w q =>
      rw [line] at er size
      have hw : w∈S.erase r := by rw [←(mem_orders.mp er).2]; simp
      have hq := (cons_order hw).mp er
      have next : f.val r=w := agrees (r,w) (by simp [schedule,eq,line])
      have tail : ∀ e∈schedule (reserveEnd owner R s) (addMark owner R s) k (historyMarks owner R s ((r,w)::h)) q,f.val e.1=e.2 := by
        intro e he
        apply agrees
        simp only [schedule,eq,line,List.mem_cons]
        exact Or.inr he
      change (reveal _ f k ((r,f.val r)::h) ((S.erase r).erase (f.val r))).reverse=_
      rw [next,ih _ _ _ hq (by simp only [List.length_cons] at size; omega) tail]
      simp only [schedule,eq,line,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,historyMarks]

theorem raw_reveal {k : ℕ} [Nonempty (Fin (endCount k))] (owner : Fin (endCount k) → V) (R : V → ℕ) (s : Finset V)
    (w : Fin (endCount k) → ℝ) :
    let p := allPairs owner R s k w
    let f : Perfect (Fin (endCount k)) := ⟨pairMate p,(output_is_pairing owner R s k (endCount_eq k) w).1⟩
    (reveal (physicalRule owner R s) f k [] univ).reverse=p := by
  dsimp only
  let l := priorityList (Tuple.sort w)
  have hl : l∈orders univ := by rw [←list_orders]; exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨nd,base⟩ := mem_orders.mp hl
  have len : l.length=2*k := by rw [←List.toFinset_card_of_nodup nd,base,card_univ,Fintype.card_fin,endCount_eq]
  exact reveal_schedule owner R s _ k [] univ l hl len (output_is_pairing owner R s k (endCount_eq k) w).2.1
end GTAll.Enumeration
