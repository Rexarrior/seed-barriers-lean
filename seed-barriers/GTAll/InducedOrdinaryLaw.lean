import GTAll.MarkArray
import GTAll.MarkGraph
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Ordinary (R : V → ℕ) := {v // R v=1}
abbrev PairIndex (V : Type*) := {e : Sym2 V // ¬e.IsDiag}

def inducedAddress (n : ℕ) (R : V → ℕ) : PairIndex (Ordinary R) ↪ Address n V :=
  ⟨fun e => Sum.inl (e.val.map Subtype.val),fun _ _ h =>
    Subtype.ext (Sym2.map.injective Subtype.val_injective (Sum.inl.inj h))⟩

/-- For every fixed labeling, all distinct pairs in the induced
    threshold-one graph carry the original product Bernoulli law. -/
theorem ordinary_pair_law (n : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Address n V => μ)).map
      (fun x (e : PairIndex (Ordinary R)) => x (inducedAddress n R e))=
      Measure.pi (fun _ : PairIndex (Ordinary R) => μ) :=
  independent_subset μ (inducedAddress n R)

omit [Fintype V] [DecidableEq V] in
/-- Equality is on adjacency of the actual induced simple graph,
    including its original unordered edge address. -/
theorem ordinary_induced_adj (n : ℕ) (R : V → ℕ) (x : Address n V → Bool)
    (u v : Ordinary R) (neq : u≠v) :
    ((graph x).induce {v | R v=1}).Adj u v ↔
      x (inducedAddress n R ⟨s(u,v),fun h => neq (Sym2.mk_isDiag_iff.mp h)⟩)=true := by
  have distinct : u.val≠v.val := fun eq => neq (Subtype.ext eq)
  change u.val≠v.val ∧ x (.inl s(u.val,v.val))=true ↔ x (.inl s(u.val,v.val))=true
  exact and_iff_right distinct

/-- Power sums over ordinary components can be rooted at every vertex.
    Each component of size z contributes z rooted terms of size z^j,
    without restricting its number of cycles. -/
theorem rooted_component_moment (H : SimpleGraph V) [DecidableEq H.ConnectedComponent] (j : ℕ) :
    let group := H.connectedComponentMk
    let z (c : H.ConnectedComponent) := (univ.filter (fun v => group v=c)).card
    (∑ c : H.ConnectedComponent,(z c:ℝ)^(j+1))=∑ v : V,(z (group v):ℝ)^j := by
  let group := H.connectedComponentMk
  let A (c : H.ConnectedComponent) := univ.filter (fun v => group v=c)
  let z (c : H.ConnectedComponent) := (A c).card
  have split : (∑ c : H.ConnectedComponent,∑ v∈A c,(z (group v):ℝ)^j)=∑ v : V,(z (group v):ℝ)^j :=
    sum_fiberwise_of_maps_to (fun v (_ : v∈(univ : Finset V)) => mem_univ (group v)) _
  change (∑ c : H.ConnectedComponent,(z c:ℝ)^(j+1))=∑ v : V,(z (group v):ℝ)^j
  rw [←split]
  apply sum_congr rfl; intro c _
  have localEq : (∑ v∈A c,(z (group v):ℝ)^j)=∑ _v∈A c,(z c:ℝ)^j :=
    sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2])
  rw [localEq,sum_const,nsmul_eq_mul,pow_succ,mul_comm]

end GTAll.Quenched
