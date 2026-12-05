import PrescribedFace.Basic
import Hypercube.MarkedCore
namespace Hypercube.PrescribedFace
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Marked

def verify (d r : ℕ) (seed : ℕ → Bool) (rank : ℕ → ℕ) (x : ℕ) : Bool :=
  if rank x = 0 then seed x else
    decide (r ≤ (((List.range d).map (fun i => Marked.flip x i)).filter (fun y => decide (rank y < rank x))).length)

theorem percolates_of_certificate {d r : ℕ} {S : Set (Vertex d)} {seed : ℕ → Bool} {rank : ℕ → ℕ}
    (placed : ∀ x < 2^d, seed x = true → bits d x ∈ S)
    (cert : checkBlock (verify d r seed rank) d 0 = true) : Percolates (hypercube d) r S := by
  classical
  suffices hh : ∀ x < 2^d, bits d x ∈ Eventually (hypercube d) r S by
    intro v
    obtain ⟨x,rfl⟩ := bits_surj d v
    exact hh x x.isLt
  intro x hx
  induction ht : rank x using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hv := block_sound cert x (Nat.zero_le _) (by simpa using hx)
    by_cases hz : rank x = 0
    · exact eventually_seed (placed _ hx (by simpa [verify,hz] using hv))
    · let ns := (neighbors d x).filter (fun y => decide (rank y < rank x))
      have hc : r ≤ ns.length := by simpa [ns,verify,hz,neighbors,Marked.flip_eq] using hv
      let T := ns.toFinset.image (bits d)
      have bound {y} (h : y ∈ ns) := neighbor_bound hx (List.mem_filter.mp h).1
      have card : T.card = ns.length := by
        rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup ((neighbors_nodup d x).filter _)]
        intro a ha b hb he
        exact bits_inj (bound (List.mem_toFinset.mp ha)) (bound (List.mem_toFinset.mp hb)) he
      apply eventually_spread T (by rwa [card])
      intro u hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
      have hm := List.mem_toFinset.mp hy
      obtain ⟨hn,hlt⟩ := List.mem_filter.mp hm
      refine ⟨?_,ih (rank y) (by simpa [ht] using of_decide_eq_true hlt) y (bound hm) rfl⟩
      obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
      rw [←he]
      exact bits_flip_adj _ _ i (List.mem_range.mp hi)

def paidSet (n k : ℕ) (p : List ℕ) : Finset (Vertex (n+k)) :=
  p.toFinset.image (bits (n+k))

theorem works_of_certificate {n k r : ℕ} {p : List ℕ} {rank : ℕ → ℕ}
    (hp : ∀ x ∈ p, 2^n ≤ x ∧ x < 2^(n+k))
    (hc : checkBlock (verify (n+k) r (markedSeed n p) rank) (n+k) 0 = true) :
    Works r n k (paidSet n k p) := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro _ h₁ h₂
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₁
    have h := hp x (List.mem_toFinset.mp hx)
    exact (Nat.not_lt.mpr h.1) ((mem_face_iff h.2).1 h₂)
  · apply percolates_of_certificate _ hc
    intro x hx hs
    simp [markedSeed] at hs
    rcases hs with hf|hp
    · exact Or.inl ((mem_face_iff hx).2 hf)
    · exact Or.inr (Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hp,rfl⟩)

theorem certified_upper {n k r : ℕ} {p : List ℕ} {rank : ℕ → ℕ}
    (hp : ∀ x ∈ p, 2^n ≤ x ∧ x < 2^(n+k))
    (hc : checkBlock (verify (n+k) r (markedSeed n p) rank) (n+k) 0 = true) :
    H r n k ≤ p.length := by
  apply (H_le (works_of_certificate hp hc)).trans
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (List.toFinset_card_le p)
end Hypercube.PrescribedFace
