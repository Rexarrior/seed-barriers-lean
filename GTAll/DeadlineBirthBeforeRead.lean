import GTAll.DeadlineFlatWord
import GTAll.ServiceProperties

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def bornBeforeSending (M : Model V C) (b : Edges V) (H : List (Event V)) : Prop :=
  ∀ (i : ℕ) (lt : i<H.length),H[i].vertex∈M.slow →
    (birth M.seed M.threshold b (H.take i) H[i].vertex).isSome=true

private theorem step_born_before (M : Model V C) (g : Geometry M) (b : Edges V)
    (s : State V C) (q : Bundle V C) (first : next M ∅ ∅ b s=some q)
    (old : bornBeforeSending M b s.history) : bornBeforeSending M b (appendBundle M s q).history := by
  let H := s.history
  let tail := expand M.walk q.source.time q.source.score q.hits
  intro i lt slow
  change i<(H++q.source::tail).length at lt
  change (H++q.source::tail)[i].vertex∈M.slow at slow
  change (birth M.seed M.threshold b ((H++q.source::tail).take i) (H++q.source::tail)[i].vertex).isSome=true
  by_cases earlier : i<H.length
  · simpa [List.getElem_append_left earlier,List.take_append_of_le_length earlier.le] using
      old i earlier (by simpa [List.getElem_append_left earlier] using slow)
  · have le : H.length ≤ i := by omega
    rw [List.getElem_append_right le] at slow ⊢
    by_cases exactRank : i=H.length
    · subst i
      simpa [H,List.take_append_of_le_length le_rfl] using
        (mem_filter.mp (physical_minimum_gap M ∅ ∅ b s q 0 first).1).2.2.2
    · have pos : 0 < i-H.length := by omega
      have inside : i-H.length < (q.source::tail).length := by simp only [List.length_append] at lt; omega
      have bit : (q.source::tail)[i-H.length]∈tail := by
        have aux (j : ℕ) (pj : 0<j) (hj : j<(q.source::tail).length) : (q.source::tail)[j]∈tail := by
          cases j with
          | zero => omega
          | succ k => exact List.getElem_mem _
        exact aux _ pos inside
      obtain ⟨a,_,h⟩ := List.mem_flatMap.mp bit
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
      have comp := (g.walk_mem a.1 a.2 v).mp hv
      have id := congrArg Event.vertex eq
      change v=(q.source::tail)[i-H.length].vertex at id
      rw [←id] at slow
      rw [g.slow v slow] at comp
      contradiction

/-- Every original slow sender has already been born strictly before its own
individual service position, including positions after instantaneous ordinary
bundles. This gives the orientation for scientific J edges. -/
theorem original_birth_before_sending (M : Model V C) (g : Geometry M) (b : Edges V)
    (f : ℕ) (s : State V C) (before : bornBeforeSending M b s.history) :
    bornBeforeSending M b (lastTraceState M b f s).history := by
  induction f generalizing s with
  | zero => exact before
  | succ f ih =>
    cases first : next M ∅ ∅ b s with
    | none => simpa [lastTraceState,bundles,first] using before
    | some q => simpa [lastTraceState,bundles,first] using ih _ (step_born_before M g b s q first before)

omit [Fintype V] in
/-- The physical graph initializer only services ordinary vertices. -/
theorem initial_born_before_sending (M : Model V C) (g : Geometry M) (b : Edges V)
    (order : List (C × V)) (fixed : ∀ a∈order,M.component a.2=some a.1) :
    bornBeforeSending M b (initial order ∅).history := by
  intro i lt slow
  let e := (initial order (∅ : Finset C)).history[i]
  have never := initial_no_slow M g order fixed ∅
  have mem : e.vertex∈M.slow∩labels (initial order ∅).history :=
    mem_inter.mpr ⟨slow,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.getElem_mem _,rfl⟩)⟩
  rw [never] at mem
  simp only [Finset.not_mem_empty] at mem

end GTAll.Service
