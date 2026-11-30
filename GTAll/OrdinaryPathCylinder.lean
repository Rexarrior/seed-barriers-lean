import GTAll.InducedOrdinaryLaw
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Combinatorics.SimpleGraph.Path

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem induced_edge_iff (n : ℕ) (R : V → ℕ) (x : Address n V → Bool)
    (e : Sym2 (Ordinary R)) (off : ¬e.IsDiag) :
    e∈((graph x).induce {v | R v=1}).edgeSet ↔ x (.inl (e.map Subtype.val))=true := by
  induction e using Sym2.ind with
  | h u v =>
    exact ordinary_induced_adj n R x u v (fun eq => off (Sym2.mk_isDiag_iff.mpr eq))

/-- The probability that every edge of a specified simple path is present
    in the actual threshold-one induced graph equals p raised to its length. -/
theorem ordinary_path_probability (n : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    {u v : Ordinary R} {H : SimpleGraph (Ordinary R)} (w : H.Walk u v) (path : w.IsPath) :
    (Measure.pi (fun _ : Address n V => μ)).real
      {x | ∀ e∈w.edges,e∈((graph x).induce {v | R v=1}).edgeSet}=(μ.real {true})^w.length := by
  let E := w.edges.toFinset
  let a : ↥E ↪ Address n V := ⟨fun e => .inl (e.val.map Subtype.val),fun _ _ h =>
    Subtype.ext (Sym2.map.injective Subtype.val_injective (Sum.inl.inj h))⟩
  let f (x : Address n V → Bool) (e : ↥E) := x (a e)
  have dist := independent_subset μ a
  have seteq : {x | ∀ e∈w.edges,e∈((graph x).induce {v | R v=1}).edgeSet}=
      f ⁻¹' {(fun _ : ↥E => true)} := by
    ext x
    change (∀ e∈w.edges,e∈((graph x).induce {v | R v=1}).edgeSet) ↔ f x=_
    constructor
    · intro ok
      funext e
      have he := List.mem_toFinset.mp e.property
      exact (induced_edge_iff n R x e.val (H.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet he))).mp (ok _ he)
    · intro ok e he
      exact (induced_edge_iff n R x e (H.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet he))).mpr
        (congrFun ok (⟨e,List.mem_toFinset.mpr he⟩ : ↥E))
  have length : E.card=w.length := (List.toFinset_card_of_nodup path.isTrail.edges_nodup).trans (w.length_edges)
  rw [seteq,←map_measureReal_apply (measurable_of_countable f) (measurableSet_singleton _)]
  change ((Measure.pi (fun _ : Address n V => μ)).map (fun x i => x (a i))).real _=_
  rw [dist,measureReal_def,←Set.univ_pi_singleton,Measure.pi_pi,ENNReal.toReal_prod]
  simp [measureReal_def,length]

omit [Fintype V] [DecidableEq V] in
/-- Connectivity is the union of the fixed simple-path cylinders in the
    complete graph on the ordinary vertices, also when source equals target. -/
theorem ordinary_reachable_cylinder (n : ℕ) (R : V → ℕ) (x : Address n V → Bool) (u v : Ordinary R) :
    ((graph x).induce {v | R v=1}).Reachable u v ↔
      ∃ w : (⊤ : SimpleGraph (Ordinary R)).Walk u v,w.IsPath ∧
        ∀ e∈w.edges,e∈((graph x).induce {v | R v=1}).edgeSet := by
  let G := (graph x).induce {v | R v=1}
  constructor
  · intro h
    obtain ⟨w,path⟩ := h.exists_isPath
    have contain := (SimpleGraph.edgeSet_subset_edgeSet.mpr (show G≤⊤ from le_top))
    let w' := w.transfer (⊤ : SimpleGraph (Ordinary R)) (fun _ he => contain (w.edges_subset_edgeSet he))
    have edges : w'.edges=w.edges := w.edges_transfer _
    have supp : w'.support=w.support := w.support_transfer _
    refine ⟨w',?_,?_⟩
    · exact SimpleGraph.Walk.IsPath.mk' (supp.symm ▸ path.support_nodup)
    · rw [edges]; exact fun _ he => w.edges_subset_edgeSet he
  · rintro ⟨w,_,ok⟩
    exact ⟨w.transfer G ok⟩

end GTAll.Quenched
