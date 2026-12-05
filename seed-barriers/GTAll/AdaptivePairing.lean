import GTAll.PriorityOrder
import Mathlib.Data.Nat.Factorial.DoubleFactorial

namespace GTAll.Pairing

open Finset

variable {E σ : Type*} [DecidableEq E]

def schedule (reserve : σ → Finset E → E) (update : σ → E → E → σ) :
    ℕ → σ → List E → List (E × E)
  | 0,_,_ => []
  | k+1,h,l =>
    let r := reserve h l.toFinset
    match l.erase r with
    | [] => []
    | w::t => (r,w)::schedule reserve update k (update h r w) t

def endpoints (P : List (E × E)) := P.flatMap (fun e => [e.1,e.2])

structure Mate (S : Finset E) (f : E → E) : Prop where
  stays : ∀ i∈S,f i∈S
  moves : ∀ i∈S,f i≠i
  reverse : ∀ i∈S,f (f i)=i

theorem mate_remove {S : Finset E} {f : E → E} (P : Mate S f) {r : E} (hr : r∈S) :
    Mate ((S.erase r).erase (f r)) f := by
  have keep {i : E} (hi : i∈(S.erase r).erase (f r)) := (mem_erase.mp (mem_erase.mp hi).2).2
  refine ⟨?_,fun i hi => P.moves i (keep hi),fun i hi => P.reverse i (keep hi)⟩
  intro i hi
  obtain ⟨na,ne,base⟩ := (show i≠f r ∧ i≠r ∧ i∈S from ⟨(mem_erase.mp hi).1,mem_erase.mp (mem_erase.mp hi).2⟩)
  apply mem_erase.mpr
  refine ⟨fun h => ne ((P.reverse i base).symm.trans ((congrArg f h).trans (P.reverse r hr))),mem_erase.mpr ⟨?_,P.stays i base⟩⟩
  exact fun h => na (by rw [← P.reverse i base,h])

theorem erase_order {S : Finset E} {l : List E} (hl : l∈orders S) (r : E) :
    l.erase r∈orders (S.erase r) := by
  obtain ⟨hn,eq⟩ := mem_orders.mp hl
  refine mem_orders.mpr ⟨hn.erase _,?_⟩
  ext i; simp [hn.mem_erase_iff,←eq]

theorem cons_order {S : Finset E} {r : E} (hr : r∈S) {l : List E} :
    r::l∈orders S ↔ l∈orders (S.erase r) := by
  constructor
  · intro h; simpa using erase_order h r
  · intro h
    obtain ⟨nd,eq⟩ := mem_orders.mp h
    have no : r∉l := by rw [←List.mem_toFinset,eq]; exact not_mem_erase _ _
    exact mem_orders.mpr ⟨List.nodup_cons.mpr ⟨no,nd⟩,by rw [List.toFinset_cons,eq,insert_erase hr]⟩

/-- A legal policy reserves any available address based on the past. The output
    covers each end exactly once whenever the initial number of ends is even. -/
theorem schedule_complete (reserve : σ → Finset E → E) (update : σ → E → E → σ)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ) (h : σ) (l : List E)
    (nd : l.Nodup) (length : l.length=2*k) :
    (endpoints (schedule reserve update k h l)).Perm l := by
  induction k generalizing h l with
  | zero => simp [List.length_eq_zero_iff.mp (by simpa using length : l.length=0),endpoints,schedule]
  | succ k ih =>
    let r := reserve h l.toFinset
    have non : l≠[] := by rintro rfl; simp at length
    have mem : r∈l := List.mem_toFinset.mp (valid _ _ (by simpa using non))
    have perm := List.perm_cons_erase mem
    have le := List.length_erase_of_mem mem
    cases he : l.erase r with
    | nil => rw [he] at le; simp at le; omega
    | cons w t =>
      rw [he] at perm le
      have nt := List.nodup_cons.mp (List.nodup_cons.mp (perm.nodup_iff.mp nd)).2
      have lt : t.length=2*k := by simp only [List.length_cons] at le; omega
      have tail := ih (update h r w) t nt.2 lt
      change (endpoints (match l.erase r with | [] => [] | w::t => (r,w)::schedule reserve update k (update h r w) t)).Perm _
      rw [he]
      exact ((tail.cons w).cons r).trans perm.symm

noncomputable def compatible (reserve : σ → Finset E → E) (update : σ → E → E → σ)
    (k : ℕ) (h : σ) (S : Finset E) (f : E → E) : Finset (List E) := by
  classical
  exact (orders S).filter (fun l => ∀ e∈schedule reserve update k h l,f e.1=e.2)

end GTAll.Pairing
