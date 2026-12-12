import Hypercube.MarkedCoordinates
import Mathlib.Data.Fin.VecNotation

namespace Hypercube.MarkedFamily
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

instance baseDecDiff {d} (a b : Cube d) : Decidable (DiffOne a b) :=
  inferInstanceAs (Decidable (∃ i : Fin d, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j))

def basePaid (n : Nat) (l : List Nat) : Finset (Cube 3 × Cube n) :=
  (l.map (decode n)).toFinset

theorem baseFills {n l} (h : Marked.MarkedBase n l) :
    Extension.Fills 4 (Extension.Box (adj 3) (adj n)) (fun v => v.1 = zeroCube ∨ v ∈ basePaid n l) := by
  intro P hc hs v
  have claim {x} (act : Marked.Active (n+3) (Marked.markedSeed n l) x) : P (decode n x) := by
    induction act with
    | start hb hseed =>
      rcases Bool.or_eq_true_iff.mp hseed with free|paid
      · exact hs _ (Or.inl (decode_low (of_decide_eq_true free)))
      · exact hs _ (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp paid,rfl⟩)))
    | spread hx s hd hk hn _ ih =>
      apply hc _ (s.map (decode n)) (hd.map_on ?_) (by simpa using hk)
      · intro w hw
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
        exact ⟨decode_adj (hn j hj), ih j hj⟩
      · intro i hi j hj
        exact decode_inj (Marked.neighbor_bound hx (hn _ hi)) (Marked.neighbor_bound hx (hn _ hj))
  obtain ⟨x,rfl⟩ := decode_surj n v
  exact claim (h.2.2.2.2 x x.isLt)

def BaseChecks (n : Nat) (l : List Nat) (w : Fin 4 → Nat) : Prop :=
  (∀ i, w i ∈ l ∧ DiffOne zeroCube (decode n (w i)).1 ∧
    ∀ j : Fin n, j.val < 4 → (decode n (w i)).2 j = decide (i.val = j.val)) ∧
  ∀ x ∈ l, (decode n x).1 ≠ zeroCube ∧ (DiffOne zeroCube (decode n x).1 → ∃ i, x = w i)

def buildBase {n l} (h : Marked.MarkedBase n l) (hn : n < 12)
    (w : Fin 4 → Nat) (hc : BaseChecks n l w) : Family n where
  paid := basePaid n l
  cost := by
    change (l.map (decode n)).toFinset.card ≤ _
    exact (List.toFinset_card_le (l.map (decode n))).trans (by simp [h.2.1, Budget.marked])
  fills := baseFills h
  outer i := (decode n (w i)).1
  helper i := (decode n (w i)).2
  placed i := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,(hc.1 i).1,rfl⟩)
  single i := adj_of_diffOne (hc.1 i).2.1
  low i := (hc.1 i).2.2
  zeros := by intro i j hh; omega
  only v hv ha := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨i,rfl⟩ := (hc.2 _ hx).2 (diffOne_of_adj ha)
    exact ⟨i,rfl⟩
  outside v hv := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (hc.2 _ hx).1

end Hypercube.MarkedFamily
