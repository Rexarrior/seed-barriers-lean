import GTAll.ServiceProperties
import GTAll.EnergyAggregation

namespace GTAll.Service

open Finset
variable {V : Type*} [DecidableEq V]

def labels (H : List (Event V)) := (H.map Event.vertex).toFinset

/-- All scores are counted on original vertex labels. -/
def scoreAt : List (Event V) → V → ℕ
  | [],_ => 0
  | e :: es,v => (if e.vertex=v then e.score else 0) + scoreAt es v

theorem scoreAt_mem {H : List (Event V)} {e : Event V} (h : e ∈ H) :
    e.score ≤ scoreAt H e.vertex := by
  induction H with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | hs
    · simp [scoreAt]
    · exact (ih hs).trans (Nat.le_add_left _ _)

theorem scoreAt_zero {H : List (Event V)} {v : V} (h : v ∉ labels H) :
    scoreAt H v = 0 := by
  induction H with
  | nil => rfl
  | cons a as ih =>
    have hv : a.vertex ≠ v := fun eq => h (by simp [labels,eq])
    have ht : v ∉ labels as := fun z => h (by simpa [labels,hv.symm] using z)
    simp [scoreAt,hv,ih ht]

theorem scoreAt_sum (H : List (Event V)) [Fintype V] :
    ∑ v ∈ labels H,scoreAt H v = (H.map Event.score).sum := by
  calc
    _ = ∑ v,scoreAt H v := by
      exact sum_subset (subset_univ _) (fun v _ hv => scoreAt_zero hv)
    _ = _ := by
      induction H with
      | nil => simp [scoreAt]
      | cons e es ih => simp [scoreAt,sum_add_distrib,ih]

omit [DecidableEq V] in
theorem scores_monotone {P H : List (Event V)} (hh : P <+: H) :
    (P.map Event.score).sum ≤ (H.map Event.score).sum := by
  obtain ⟨extra,rfl⟩ := hh
  simp

theorem witness_scores {Q P : List (Event V)} (distinct : (Q.map Event.vertex).Nodup)
    (mem : ∀ q ∈ Q,q ∈ P) :
    (Q.map Event.score).sum ≤ ∑ v ∈ labels Q,scoreAt P v := by
  induction Q with
  | nil => simp [labels]
  | cons e es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have hn : e.vertex ∉ labels es := by simpa [labels] using fresh
    have eq : labels (e::es) = insert e.vertex (labels es) := by simp [labels]
    rw [eq,sum_insert hn]
    exact Nat.add_le_add (scoreAt_mem (mem _ List.mem_cons_self))
      (ih tail (fun q hq => mem q (List.mem_cons_of_mem _ hq)))

theorem parents_distinct {V : Type*} (r : V → ℕ) (b : Edges V) (H : List (Event V))
    (u : V) (uniq : (H.map Event.vertex).Nodup) : ((parents r b H u).map Event.vertex).Nodup := by
  have sb : List.Sublist (parents r b H u) H := (List.take_sublist _ _).trans List.filter_sublist
  exact uniq.sublist (sb.map Event.vertex)

theorem parent_monomial_bound {V : Type*} [Fintype V] [LinearOrder V]
    (S : Finset V) (r : V → ℕ) (b : Edges V) (H P : List (Event V)) (u : V) (k : ℕ)
    (ns : u ∉ S) (threshold : r u = k+1) (size : (parents r b H u).length = r u)
    (distinct : (H.map Event.vertex).Nodup) (pre : H <+: P) :
    (score S r b H u : ℝ) ≤ GTAll.Energy.parentMajorant (GTAll.Energy.edgeAt u)
      (labels P) k (fun v => (scoreAt P v : ℝ)) b := by
  let Q := parents r b H u
  have d := parents_distinct r b H u distinct
  have incl {e} (he : e ∈ Q) := parent_prefix pre he
  have hsub : labels Q ⊆ labels P := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,(incl he).1,rfl⟩)
  have hc : (labels Q).card = k+1 := by
    rw [labels,List.toFinset_card_of_nodup d,List.length_map,size,threshold]
  have bit {v : V} (hv : v ∈ labels Q) : b ((GTAll.Energy.edgeAt u) v) = true := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (incl he).2
  have maj := GTAll.Energy.score_le_parentMajorant (GTAll.Energy.edgeAt u)
    (fun v => (scoreAt P v : ℝ)) (fun _ _ => Nat.cast_nonneg _) hsub hc b (fun _ => bit)
  have bound := witness_scores d (fun q hq => (incl hq).1)
  apply le_trans _ maj
  simp only [score,if_neg ns,Nat.cast_add,threshold]
  apply add_le_add_left
  exact_mod_cast bound

end GTAll.Service
