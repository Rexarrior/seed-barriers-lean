import GTAll.OrdinaryExplorationLaw

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical

/-- Number of visits of a queue started at q and charged every mark in each
row as a fresh child. Previously discovered vertices may be counted again. -/
def busyVisits : List ℕ → ℕ → ℕ
  | [],_ => 0
  | _::_,0 => 0
  | a::tail,q+1 => 1+busyVisits tail (q+a)

theorem busy_visits_lower (rows : List ℕ) (t q : ℕ) (room : t≤rows.length)
    (survives : ∀ i<t,i<q+(rows.take i).sum) : t≤busyVisits rows q := by
  induction rows generalizing t q with
  | nil => simp at room; simp [room,busyVisits]
  | cons a tail ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases q with
      | zero => simpa using survives 0 (Nat.zero_lt_succ _)
      | succ q =>
        have rem : t≤tail.length := by simpa using room
        have live (i : ℕ) (h : i<t) : i<q+a+(tail.take i).sum := by
          have x := survives (i+1) (by omega)
          simp only [List.take_succ_cons,List.sum_cons] at x
          omega
        simpa only [busyVisits,Nat.one_add,Nat.succ_le_succ_iff] using ih t (q+a) rem live

variable {V : Type*} [Fintype V] [DecidableEq V]

def rowSizes {n : ℕ} (X : Cell n V → Bool) :=
  List.ofFn (fun i : Fin n => (univ.filter (fun v : V => X (i,v)=true)).card)

omit [DecidableEq V] in
private theorem prefix_row_sizes {n : ℕ} (X : Cell n V → Bool) (i : ℕ) (inside : i≤n) :
    ((rowSizes X).take i).sum=∑ v : V,count X i v := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    have lt : i<n := by omega
    have len : i<(rowSizes X).length := by simp [rowSizes,lt]
    have next (v : V) : count X (i+1) v=count X i v+(if X (⟨i,lt⟩,v)=true then 1 else 0) :=
      count_step X ⟨i,lt⟩ v
    rw [List.take_succ_eq_append_getElem len,List.sum_append,List.sum_singleton,ih (by omega)]
    simp [rowSizes,next,sum_add_distrib,←sum_filter]

/-- Pathwise domination of the true original root component by the busy
period of the iid completed Bernoulli rows, capped at the finite horizon. -/
theorem component_le_busy_visits (n : ℕ) (room : Fintype.card V≤n) (u : V) (b : Address n V → Bool) :
    (univ.filter (fun v => (graph b).Reachable u v)).card≤
      busyVisits (rowSizes (latent {u} (fun _ => 1) b)) 1 := by
  let X := latent {u} (fun _ => 1) b
  let c := (univ.filter (fun v => (graph b).Reachable u v)).card
  have cap : c≤n := (card_le_univ _).trans room
  apply busy_visits_lower _ c 1 (by simpa [rowSizes] using cap)
  intro i hi
  rw [prefix_row_sizes X i (hi.le.trans cap)]
  have charge := large_component_requires_marks u n i room b hi
  change i≤∑ v,count X i v at charge
  omega

end GTAll.Quenched
