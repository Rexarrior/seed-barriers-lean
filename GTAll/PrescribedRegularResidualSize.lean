import GTAll.PrescribedRegularOriginalBadSet
namespace GTAll.Prescribed
open Finset GTAll.GraphPorts

/-- Labelled product stubs give exactly the ordinary class of simple
d-regular graphs, vertex by vertex, independently of the port labelling. -/
theorem regular_product_port_classes (n d : ℕ) (i : Fin n) :
    Fintype.card (Port (Prod.fst : Fin n × Fin d → Fin n) i)=d := by
  let e : Port (Prod.fst : Fin n × Fin d → Fin n) i ≃ Fin d :=
    ⟨fun x => x.val.2,fun y => ⟨(i,y),rfl⟩,fun x => Subtype.ext (Prod.ext x.property.symm rfl),fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_fin]

/-- A possible nonempty threshold-capped residual has at least d+1-cap
distinct vertices even before invoking any random graph estimate. -/
theorem original_regular_residual_minimum_size (n d cap m : ℕ)
    (G : DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n)) (event : G∈regularResidualAt n d cap m) :
    d+1-cap≤m := by
  classical
  obtain ⟨R,bound,S,nonempty,sz⟩ := event
  let A := GTAll.closure G.val R S
  obtain ⟨i,hi⟩ := nonempty
  have deg : G.val.degree i=d := by
    rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card,G.property,regular_product_port_classes]
  have outside : (G.val.neighborFinset i∩A).card<R i := by
    by_contra! hit
    apply mem_compl.mp hi
    rw [←GTAll.closure_fixed G.val R S]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hit⟩)
  have inside : (G.val.neighborFinset i \ A).card≤m := by
    rw [sdiff_eq_inter_compl]
    exact (card_le_card inter_subset_right).trans_eq sz
  have total := card_sdiff_add_card_inter (G.val.neighborFinset i) A
  rw [SimpleGraph.card_neighborFinset_eq_degree,deg] at total
  have c := outside.trans_le (bound i)
  omega
end GTAll.Prescribed
