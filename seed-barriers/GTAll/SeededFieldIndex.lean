import GTAll.OriginalEnergyContraction

namespace GTAll.Service
open Finset
variable {n : ℕ}

local instance (priority := 2000) seedIndexVertexEq : DecidableEq (Vertex n) :=
  (inferInstance : LinearOrder (Vertex n)).toDecidableEq

/-- A component in the simulator's time-zero record contains an actual seed
    of the graph. This identifies the index set of the normalized field. -/
theorem initially_seen_iff_seed (r : Vertex n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Vertex n)) (π : Equiv.Perm (Vertex n))
    (c : H.ConnectedComponent) :
    c∈(initial (graphInitial r H S (labelOrder π)) ∅).seen ↔ ∃ v∈S,ordinaryComponent r H v=some c := by
  let Q := graphInitial r H S (labelOrder π)
  have seen : c∈(initial Q ∅).seen ↔ c∈Q.map Prod.fst := by simp [initial]
  rw [seen]
  constructor
  · intro hc
    obtain ⟨⟨d,v⟩,hv,eq⟩ := List.mem_map.mp hc
    change d=c at eq
    subst d
    exact ((graph_initial_mem r H S (labelOrder π) v c).mp hv).2.2
  · rintro ⟨v,hv,comp⟩
    exact List.mem_map.mpr ⟨(c,v),(graph_initial_mem r H S (labelOrder π) v c).mpr
      ⟨labelOrder_covers π v,comp,v,hv,comp⟩,rfl⟩

end GTAll.Service
