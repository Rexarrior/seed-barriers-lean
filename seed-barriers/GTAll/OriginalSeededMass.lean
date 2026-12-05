import GTAll.SeededFieldIndex

namespace GTAll.Service
open Finset
open Classical
variable {n : ℕ}
local instance (priority := 2000) seedMassVertexEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The time-zero traversal of the actual graph counts the full mass of
    its seeded ordinary components, once per vertex even if a component
    contains several seeds or cycles. -/
theorem graph_initial_component_mass (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    let L := graphInitial r H S (labelOrder π)
    let T := (initial L ∅).seen
    L.length=∑ c∈T,(univ.filter (fun v => ordinaryComponent r H v=some c)).card := by
  let L := graphInitial r H S (labelOrder π)
  let T := (initial L ∅).seen
  let Q := L.toFinset
  have nd : L.Nodup := (graph_initial_nodup r H S _ (labelOrder_unique π)).of_map Prod.snd
  have covered (a : H.ConnectedComponent × Fin n) (ha : a∈Q) : a.1∈T := by
    apply (initially_seen_iff_seed r H S π a.1).mpr
    exact ((graph_initial_mem r H S _ a.2 a.1).mp (List.mem_toFinset.mp ha)).2.2
  have fiber (c : H.ConnectedComponent) (hc : c∈T) :
      (Q.filter (fun a => a.1=c)).card=(univ.filter (fun v => ordinaryComponent r H v=some c)).card := by
    apply card_bij (fun a _ => a.2)
    · rintro ⟨a,v⟩ mem
      obtain ⟨inL,eq⟩ := mem_filter.mp mem
      change a=c at eq; subst a
      exact mem_filter.mpr ⟨mem_univ _,((graph_initial_mem r H S _ v c).mp (List.mem_toFinset.mp inL)).2.1⟩
    · intro a ha b hb eq
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
    · intro v hv
      refine ⟨(c,v),mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,rfl⟩,rfl⟩
      exact (graph_initial_mem r H S _ v c).mpr ⟨labelOrder_covers π _,(mem_filter.mp hv).2,
        (initially_seen_iff_seed r H S π c).mp hc⟩
  change L.length=∑ c∈T,_
  exact (List.toFinset_card_of_nodup nd).symm.trans
    ((card_eq_sum_card_fiberwise covered).trans (sum_congr rfl fiber))

end GTAll.Service
