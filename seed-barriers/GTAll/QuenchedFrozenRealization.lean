import GTAll.QuenchedReconstructedGraph
namespace GTAll.ERCenter
open Finset GTAll.Marks GTAll.Quenched GTAll.Service
open scoped Classical

/-- Every prescribed labelled ordinary graph together with every assignment of
free undirected edges has a simultaneous realization by the original graph
coordinates. No positivity of its probability or of the seed law is used. -/
theorem realize_frozen_graph_and_free_bits {V : Type*} [Fintype V] [LinearOrder V]
    (N : ℕ) (r : V → ℕ) (H : SimpleGraph (Ordinary r))
    (y : ↥(randomEdges (univ.filter (fun i => 2≤r i))) → Bool) :
    ∃ x : Address N V → Bool,(graph x).induce {v | r v=1}=H ∧ ∀ e,x (.inl e.val)=y e := by
  let D := randomEdges (univ.filter (fun i => 2≤r i))
  let addr := frozenEdgeEmbedding N r
  let bits : PairIndex (Ordinary r) ⊕ ↥D → Bool := Sum.elim (fun i => decide (i.val∈H.edgeSet)) y
  let x := Function.extend addr bits (fun _ => false)
  have on (i) : x (addr i)=bits i := addr.injective.extend_apply _ _ i
  refine ⟨x,?_,fun e => on (.inr e)⟩
  ext u v
  by_cases same : u=v
  · subst v
    simp
  let i : PairIndex (Ordinary r) := ⟨s(u,v),fun h => same (Sym2.mk_isDiag_iff.mp h)⟩
  have correct : x (inducedAddress N r i)=decide (i.val∈H.edgeSet) := on (.inl i)
  rw [ordinary_induced_adj N r x u v same]
  change x (inducedAddress N r i)=true ↔ H.Adj u v
  rw [correct,decide_eq_true_eq]
  exact H.mem_edgeSet
end GTAll.ERCenter
