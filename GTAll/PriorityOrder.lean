import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace GTAll.Pairing

open Finset

variable {E : Type*} [DecidableEq E]

/-- Orders on a prescribed end set, with no repeated end. -/
noncomputable def orders (S : Finset E) := S.toList.permutations'.toFinset

theorem mem_orders {S : Finset E} {l : List E} :
    l∈orders S ↔ l.Nodup ∧ l.toFinset=S := by
  rw [orders,List.mem_toFinset,List.mem_permutations']
  constructor
  · intro perm
    exact ⟨perm.nodup_iff.mpr S.nodup_toList,(List.toFinset_eq_of_perm _ _ perm).trans S.toList_toFinset⟩
  · rintro ⟨hl,eq⟩
    apply List.perm_ext_iff_of_nodup hl S.nodup_toList |>.mpr
    intro x; rw [←List.mem_toFinset,eq,Finset.mem_toList]

theorem orders_card (S : Finset E) : (orders S).card=S.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup ((List.permutations_perm_permutations' S.toList).nodup_iff.mp (List.nodup_permutations _ S.nodup_toList)),
    ←(List.permutations_perm_permutations' S.toList).length_eq,List.length_permutations,S.length_toList]

omit [DecidableEq E] in
private theorem insertions_aux (r : List E) (a : E) :
    ∀ u∈List.permutations'Aux a r,∃ l t,r=l++t ∧ u=l++a::t := by
  induction r with
  | nil => simp [List.permutations'Aux]
  | cons x xs ih =>
    intro u hu
    simp only [List.permutations'Aux,List.mem_cons,List.mem_map] at hu
    rcases hu with rfl|⟨q,hq,rfl⟩
    · exact ⟨[],x::xs,rfl,rfl⟩
    · obtain ⟨l,t,h,rfl⟩ := ih _ hq
      exact ⟨x::l,t,by rw [h]; rfl,rfl⟩

omit [DecidableEq E] in
private theorem insertion_mem (a : E) (l t : List E) :
    l++a::t∈List.permutations'Aux a (l++t) := by
  induction l with
  | nil => cases t <;> simp [List.permutations'Aux]
  | cons x xs ih =>
    simp only [List.cons_append,List.permutations'Aux,List.mem_cons,List.mem_map]
    exact Or.inr ⟨_,ih,rfl⟩

/-- All preimages of erasing a reserved end are precisely its possible insertion positions. -/
theorem erase_fibre (S : Finset E) {a : E} (ha : a∈S) {r : List E} (hr : r∈orders (S.erase a)) :
    (orders S).filter (fun l => l.erase a=r)=(List.permutations'Aux a r).toFinset := by
  obtain ⟨rn,rs⟩ := mem_orders.mp hr
  have na : a∉r := by rw [←List.mem_toFinset,rs]; exact not_mem_erase _ _
  ext l
  rw [mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨hl,eq⟩
    have al : a∈l := by rw [←List.mem_toFinset,(mem_orders.mp hl).2]; exact ha
    obtain ⟨u,t,_,e,d⟩ := List.exists_erase_eq al
    rw [←eq,d,e]; exact insertion_mem a u t
  · intro hl
    obtain ⟨u,t,eq,rfl⟩ := insertions_aux r a _ hl
    have no : a∉u++t := eq ▸ na
    have perm : (u++a::t).Perm (a::r) := by rw [eq]; exact List.perm_middle
    refine ⟨mem_orders.mpr ⟨perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨na,rn⟩),?_⟩,?_⟩
    · rw [List.toFinset_eq_of_perm _ _ perm,List.toFinset_cons,rs,insert_erase ha]
    · rw [List.erase_append_right _ (fun h => no (List.mem_append_left _ h)),List.erase_cons_head,←eq]

theorem erase_fibre_card (S : Finset E) {a : E} (ha : a∈S) {r : List E} (hr : r∈orders (S.erase a)) :
    ((orders S).filter (fun l => l.erase a=r)).card=S.card := by
  have rs := (mem_orders.mp hr).2
  have na : a∉r := by rw [←List.mem_toFinset,rs]; exact not_mem_erase _ _
  rw [erase_fibre S ha hr,List.toFinset_card_of_nodup (List.nodup_permutations'Aux_of_not_mem _ _ na),
    List.length_permutations'Aux,←List.toFinset_card_of_nodup (mem_orders.mp hr).1,rs,card_erase_of_mem ha]
  have pos := Finset.card_pos.mpr ⟨a,ha⟩
  omega

end GTAll.Pairing
