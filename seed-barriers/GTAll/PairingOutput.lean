import GTAll.ClockBootstrap

namespace GTAll.ClockQueue

open Finset GTAll.Pairing GTAll.Clocks

def pairMate {E : Type*} [DecidableEq E] : List (E × E) → E → E
  | [],x => x
  | e::p,x => if x=e.1 then e.2 else if x=e.2 then e.1 else pairMate p x

theorem pairMate_edge {E : Type*} [DecidableEq E] (p : List (E × E)) (nd : (endpoints p).Nodup) :
    ∀ e∈p,e.1≠e.2 ∧ pairMate p e.1=e.2 ∧ pairMate p e.2=e.1 := by
  induction p with
  | nil => simp
  | cons e t ih =>
    change (e.1::e.2::endpoints t).Nodup at nd
    obtain ⟨first,other⟩ := List.nodup_cons.mp nd
    obtain ⟨second,tail⟩ := List.nodup_cons.mp other
    have diff : e.1≠e.2 := fun h => first (List.mem_cons.mpr (Or.inl h))
    have no : e.1∉endpoints t := fun he => first (List.mem_cons_of_mem _ he)
    intro v hv
    rcases List.mem_cons.mp hv with rfl|old
    · exact ⟨diff,by simp [pairMate],by simp [pairMate,diff.symm]⟩
    · have in1 : v.1∈endpoints t := List.mem_flatMap.mpr ⟨v,old,by simp⟩
      have in2 : v.2∈endpoints t := List.mem_flatMap.mpr ⟨v,old,by simp⟩
      have a : v.1≠e.1 := fun h => no (h ▸ in1)
      have b : v.2≠e.1 := fun h => no (h ▸ in2)
      have c : v.1≠e.2 := fun h => second (h ▸ in1)
      have d : v.2≠e.2 := fun h => second (h ▸ in2)
      simpa [pairMate,a,b,c,d] using ih tail v old

theorem complete_mate {E : Type*} [DecidableEq E] [Fintype E] (p : List (E × E))
    (nd : (endpoints p).Nodup) (full : ∀ i,i∈endpoints p) :
    Mate univ (pairMate p) ∧ ∀ e∈p,pairMate p e.1=e.2 := by
  have valid (i : E) : pairMate p i≠i ∧ pairMate p (pairMate p i)=i := by
    obtain ⟨e,he,hi⟩ := List.mem_flatMap.mp (full i)
    obtain ⟨diff,l,r⟩ := pairMate_edge p nd e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · rw [l,r]; exact ⟨diff.symm,rfl⟩
    · rw [r,l]; exact ⟨diff,rfl⟩
  exact ⟨⟨fun _ _ => mem_univ _,fun i _ => (valid i).1,fun i _ => (valid i).2⟩,
    fun e he => (pairMate_edge p nd e he).2.1⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def allPairs {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (time : Fin n → ℝ) := schedule (reserveEnd owner R seed) (addMark owner R seed) k ∅
      (priorityList (Tuple.sort time))

/-- The actual output defines a perfect, fixed-point-free involution for every
    clock sample, including ties assigned by the deterministic sorting convention. -/
theorem output_is_pairing {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (even : n=2*k) (time : Fin n → ℝ) :
    let p := allPairs owner R seed k time
    Mate univ (pairMate p) ∧ (∀ e∈p,pairMate p e.1=e.2) ∧ ∀ i,i∈endpoints p := by
  let L := priorityList (Tuple.sort time)
  have lp : L∈orders univ := by rw [←list_orders]; exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨nd,base⟩ := mem_orders.mp lp
  have len : L.length=2*k := by rw [←List.toFinset_card_of_nodup nd,base,card_univ,Fintype.card_fin,even]
  have perm := schedule_complete _ (addMark owner R seed) (reserve_valid owner R seed) k ∅ L nd len
  have full (i : Fin n) : i∈endpoints (allPairs owner R seed k time) :=
    perm.mem_iff.mpr (by rw [←List.mem_toFinset,base]; exact mem_univ _)
  obtain ⟨perfect,agrees⟩ := complete_mate _ (perm.nodup_iff.mpr nd) full
  exact ⟨perfect,agrees,full⟩

/-- Exact pushforward atom for the complete mate assignment on the original clock space. -/
theorem output_probability {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (even : n=2*k) (f : Fin n → Fin n) (mate : Mate univ f) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => lifetime)).real
      {time | pairMate (allPairs owner R seed k time)=f}=(Nat.doubleFactorial (2*k):ℝ)/n.factorial := by
  have eq : {time | pairMate (allPairs owner R seed k time)=f}=
      {time | ∀ e∈allPairs owner R seed k time,f e.1=e.2} := by
    ext time
    obtain ⟨fm,ok,all⟩ := output_is_pairing owner R seed k even time
    exact ⟨fun h => h ▸ ok,fun h => mate_unique all fm mate ok h⟩
  rw [eq]; exact bootstrap_pairing_probability owner R seed k even f mate

end GTAll.ClockQueue
