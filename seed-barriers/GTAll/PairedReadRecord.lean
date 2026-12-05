import GTAll.PhysicalUnread
import GTAll.StoppedRowIsometry

namespace GTAll.Service

open Finset GTAll.Revealment GTAll.Energy
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

structure PrefixRecord (V C : Type*) [DecidableEq V] where
  lower : List (Bundle V C)
  upper : List (Bundle V C)
  observed : Edges V

noncomputable def seenPairs (low up : Model V C) (s : State V C) (e : Sym2 V)
    (l h : List (Bundle V C)) :=
  (readEdges low (l.foldl (appendBundle low) s).history ∪
    readEdges up (h.foldl (appendBundle up) s).history).erase e

/-- Full lower history together with the upper history before a fixed
    potential service step. Freezing the union of their used-endpoint bits
    also freezes all intervening common services. -/
noncomputable def pairedRecord (low up : Model V C) (s : State V C) (e : Sym2 V) (fuel k : ℕ)
    (x : Edges V) : PrefixRecord V C :=
  let l := bundles low ∅ ∅ (Function.update x e false) fuel s
  let h := bundles up ∅ ∅ (Function.update x e true) k s
  ⟨l,h,splice (seenPairs low up s e l h) x (fun _ => false)⟩

theorem forced_prefix_stable (M : Model V C) (g : Geometry M) (s : State V C) (e : Sym2 V)
    (on : Bool) (f : ℕ) (x y : Edges V)
    (same : ∀ i∈(readEdges M (((bundles M ∅ ∅ (Function.update x e on) f s).foldl (appendBundle M) s).history)).erase e,
      y i=x i) : bundles M ∅ ∅ (Function.update y e on) f s=bundles M ∅ ∅ (Function.update x e on) f s := by
  symm
  apply completed_history_cylinder M g
  intro i hi
  by_cases hit : i=e
  · subst i; simp
  · simp only [Function.update_of_ne hit]
    exact (same i (mem_erase.mpr ⟨hit,hi⟩)).symm

theorem paired_record_fiber (low up : Model V C) (gl : Geometry low) (gu : Geometry up)
    (s : State V C) (e : Sym2 V) (fuel k : ℕ) (x y : Edges V) :
    let R := pairedRecord low up s e fuel k
    let I := seenPairs low up s e (R x).lower (R x).upper
    R y=R x ↔ ∀ i∈I,y i=(R x).observed i := by
  classical
  let R := pairedRecord low up s e fuel k
  let addr (r : PrefixRecord V C) := seenPairs low up s e r.lower r.upper
  have values (z : Edges V) (i) (hi : i∈addr (R z)) : (R z).observed i=z i := if_pos hi
  constructor
  · intro eq i hi
    change R y=R x at eq
    have use : i∈addr (R y) := eq.symm ▸ hi
    exact (values y i use).symm.trans (congrArg (fun r : PrefixRecord V C => r.observed i) eq)
  · intro agree
    have same (i) (hi : i∈addr (R x)) := (agree i hi).trans (values x i hi)
    have l : (R y).lower=(R x).lower := by
      apply forced_prefix_stable low gl
      intro i hi
      exact same i (mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_union_left _ (mem_erase.mp hi).2⟩)
    have h : (R y).upper=(R x).upper := by
      apply forced_prefix_stable up gu
      intro i hi
      exact same i (mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_union_right _ (mem_erase.mp hi).2⟩)
    have ad : addr (R y)=addr (R x) := by simp only [addr,l,h]
    have val : (R y).observed=(R x).observed := by
      funext i
      by_cases used : i∈addr (R x)
      · exact (values y i (ad ▸ used)).trans (agree _ used)
      · change (if i∈addr (R y) then y i else false)=(if i∈addr (R x) then x i else false)
        rw [ad,if_neg used,if_neg used]
    change R y=R x
    have ext (a b : PrefixRecord V C) (ha : a.lower=b.lower) (hb : a.upper=b.upper) (hc : a.observed=b.observed) : a=b := by
      cases a; cases b; simp_all
    exact ext _ _ l h val

/-- Concrete instance of the adapted record used by the one-row isometry.
    Any finite potential upper step may be selected: separate extra-row
    indexing is unnecessary if common rows have zero response. -/
noncomputable def physicalRowRecord (low up : Model V C) (gl : Geometry low) (gu : Geometry up)
    (s : State V C) (e : Sym2 V) (fuel k : ℕ) : RowRecord (Sym2 V) (PrefixRecord V C) where
  tag := pairedRecord low up s e fuel k
  read := fun r => seenPairs low up s e r.lower r.upper
  ref := PrefixRecord.observed
  fiber := paired_record_fiber low up gl gu s e fuel k

end GTAll.Service
