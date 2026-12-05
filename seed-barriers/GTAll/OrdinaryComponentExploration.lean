import GTAll.MarkArray
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-source bootstrap with threshold one gives exactly the connected
    component on every finite simple graph, including isolated roots. -/
theorem threshold_one_component (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    closure G (fun _ => 1) {u}=univ.filter (fun v => G.Reachable u v) := by
  let C := closure G (fun _ => 1) {u}
  let A := univ.filter (fun v => G.Reachable u v)
  have law := closure_least G (fun _ => 1) {u}
  have root : u∈C := law.1 (mem_singleton_self _)
  have spread {x y : V} (xy : G.Adj x y) (hx : x∈C) : y∈C := by
    change y∈closure G (fun _ => 1) {u}
    rw [←law.2.1]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,card_pos.mpr
      ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,hx⟩⟩⟩)
  have along {x y : V} (walk : G.Walk x y) : x∈C → y∈C := by
    induction walk with
    | nil => exact id
    | cons h t ih => exact fun hx => ih (spread h hx)
  apply Subset.antisymm
  · apply law.2.2 A
    · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩)
    · apply Subset.antisymm _ (subset_step G _ A)
      intro v hv
      rcases mem_union.mp hv with old|new
      · exact old
      · obtain ⟨w,hw⟩ := card_pos.mp (mem_filter.mp new).2
        obtain ⟨edge,yes⟩ := mem_inter.mp hw
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp yes).2.trans ((G.mem_neighborFinset _ _).mp edge).symm.reachable⟩
  · intro v hv
    obtain ⟨path⟩ := (mem_filter.mp hv).2
    exact along path root

/-- Conditional on a root component surviving more than k exploration
    steps, the first k rows contain at least k marks even when the
    bootstrap tape includes post-stopping or previously tested cells. -/
theorem large_component_requires_marks (u : V) (n k : ℕ) (room : Fintype.card V≤n)
    (b : Address n V → Bool)
    (big : k<(univ.filter (fun v => (graph b).Reachable u v)).card) :
    k≤∑ v : V,count (latent {u} (fun _ => 1) b) k v := by
  let X := latent {u} (fun _ => 1) b
  let H := univ.filter (fun v => 1≤count X k v)
  have before : k<(closure (graph b) (fun _ => 1) {u}).card := by simpa only [threshold_one_component] using big
  have live := (graph_extinction room {u} (fun _ => 1) b).2.2 k before
  change k<(({u} : Finset V)∪H).card at live
  have upper := card_union_le ({u} : Finset V) H
  have charged : H.card≤∑ v : V,count X k v := by
    calc
      _ = ∑ v : V,if v∈H then 1 else 0 := by simp
      _ ≤ _ := sum_le_sum (fun v _ => by
        by_cases hv : v∈H
        · simpa only [if_pos hv] using (mem_filter.mp hv).2
        · simp [hv])
  simp only [card_singleton] at upper
  change k≤∑ v : V,count X k v
  omega

end GTAll.Quenched
