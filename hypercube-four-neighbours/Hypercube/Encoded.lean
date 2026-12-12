import Hypercube.Dynamics
import Hypercube.MarkedCore

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
namespace Hypercube

theorem encoded_eventually {d : ℕ} {seed : ℕ → Bool} {A : Set (Fin d → Bool)}
    (placed : ∀ x < 2^d, seed x = true → bits d x ∈ A)
    {x : ℕ} (h : Marked.Active d seed x) :
    bits d x ∈ Eventually (hypercube d) 4 A := by
  classical
  induction h with
  | start hb hs => exact eventually_seed (placed _ hb hs)
  | @spread x hx ns hd hc hn ha ih =>
    let T := ns.toFinset.image (bits d)
    have hcard : T.card = ns.length := by
      change (ns.toFinset.image _).card = _
      rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hd]
      intro a ha b hb he
      exact bits_inj (Marked.neighbor_bound hx (hn _ (List.mem_toFinset.mp ha)))
        (Marked.neighbor_bound hx (hn _ (List.mem_toFinset.mp hb))) he
    apply eventually_spread T (by rwa [hcard])
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    have hm := List.mem_toFinset.mp hy
    refine ⟨?_,ih y hm⟩
    obtain ⟨i,hi,he⟩ := List.mem_map.mp (hn y hm)
    rw [← he]
    exact bits_flip_adj _ _ i (List.mem_range.mp hi)

theorem encoded_upper (d : ℕ) (paid : List ℕ)
    (h : ∀ x < 2^d, Marked.Active d (fun y => paid.contains y) x) :
    m (hypercube d) 4 ≤ paid.length := by
  classical
  let T := paid.toFinset.image (bits d)
  have hp : Percolates (hypercube d) 4 (T : Set _) := by
    intro v
    obtain ⟨x,rfl⟩ := bits_surj d v
    apply encoded_eventually (seed := fun y => paid.contains y) _ (h x x.isLt)
    intro y _ hy
    exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr (List.contains_iff_mem.mp hy),rfl⟩
  apply (minimum_le hp).trans
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (List.toFinset_card_le paid)
end Hypercube
