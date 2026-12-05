import GTAll.InducedOrdinaryLaw
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

namespace GTAll.Quenched
open Finset
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def graphSecondPower (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] : ℝ :=
  ∑ c : G.ConnectedComponent,((univ.filter (fun v => G.connectedComponentMk v=c)).card:ℝ)^2

/-- S₂ counts ordered pairs of connected vertices on any graph. All
    quantities have the same original vertex set. -/
theorem graph_second_ordered_pairs (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] :
    graphSecondPower G=∑ u : V,((univ.filter (fun v => G.Reachable u v)).card:ℝ) := by
  let z (c : G.ConnectedComponent) := (univ.filter (fun v => G.connectedComponentMk v=c)).card
  let group := G.connectedComponentMk
  let B (c : G.ConnectedComponent) := univ.filter (fun v => group v=c)
  have split : (∑ c : G.ConnectedComponent,∑ u∈B c,(z (group u):ℝ))=∑ u : V,(z (group u):ℝ) :=
    sum_fiberwise_of_maps_to (fun u (_ : u∈(univ : Finset V)) => mem_univ (group u)) _
  have identity : graphSecondPower G=∑ u : V,(z (group u):ℝ) := by
    rw [←split]
    unfold graphSecondPower
    apply sum_congr rfl; intro c _
    have eq : (∑ u∈B c,(z (group u):ℝ))=∑ _u∈B c,(z c:ℝ) :=
      sum_congr rfl (fun _ hu => by rw [(mem_filter.mp hu).2])
    rw [eq,sum_const,nsmul_eq_mul,pow_two]
  apply identity.trans
  apply sum_congr rfl; intro u _
  have sets : (univ.filter (fun v => G.connectedComponentMk v=G.connectedComponentMk u))=univ.filter (fun v => G.Reachable u v) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm
  exact congrArg (fun s : Finset V => (s.card:ℝ)) sets

end GTAll.Quenched
