import GTAll.OrdinaryPathCylinder
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- First-moment bound for a two-point connection in the *physical*
    induced graph. The sum is finite and ranges over actual simple
    paths in the complete graph on the frozen ordinary labels. -/
theorem ordinary_two_point_bound (n : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] (u v : Ordinary R) :
    (Measure.pi (fun _ : Address n V => μ)).real {x | ((graph x).induce {v | R v=1}).Reachable u v}≤
      ∑ w : (⊤ : SimpleGraph (Ordinary R)).Path u v,(μ.real {true})^w.val.length := by
  let P := Measure.pi (fun _ : Address n V => μ)
  let C (w : (⊤ : SimpleGraph (Ordinary R)).Path u v) := {x : Address n V → Bool |
    ∀ e∈w.val.edges,e∈((graph x).induce {v | R v=1}).edgeSet}
  have union : {x : Address n V → Bool | ((graph x).induce {v | R v=1}).Reachable u v}=⋃ w,C w := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,ordinary_reachable_cylinder]
    exact ⟨fun ⟨w,path,pres⟩ => ⟨⟨w,path⟩,pres⟩,fun ⟨w,ok⟩ => ⟨w.val,w.property,ok⟩⟩
  rw [union]
  exact (measureReal_iUnion_fintype_le (μ:=P) C).trans_eq (sum_congr rfl (fun w _ =>
    ordinary_path_probability n R μ w.val w.property))

/-- Deterministic counting bound for all possible ordered walks from a
    fixed vertex, summing over endpoints, including the empty walk. -/
theorem walk_shell_bound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u : V) :
    (∑ v : V,(G.finsetWalkLength k u v).card)≤(Fintype.card V)^k := by
  induction k generalizing u with
  | zero =>
    have count (v : V) : (G.finsetWalkLength 0 u v).card=if u=v then 1 else 0 := by
      by_cases eq : u=v
      · subst v; simp [SimpleGraph.finsetWalkLength]
      · simp [SimpleGraph.finsetWalkLength,eq]
    simp [count]
  | succ k ih =>
    let W (w : G.neighborSet u) (v : V) := (G.finsetWalkLength k w.val v).card
    have step (v : V) : (G.finsetWalkLength (k+1) u v).card ≤ ∑ w : G.neighborSet u,W w v := by
      unfold SimpleGraph.finsetWalkLength
      exact (card_biUnion_le).trans_eq (sum_congr rfl (fun _ _ => card_map _))
    calc
      _ ≤ ∑ v : V,∑ w : G.neighborSet u,W w v := sum_le_sum (fun v _ => step v)
      _ = ∑ w : G.neighborSet u,∑ v : V,W w v := sum_comm
      _ ≤ ∑ _w : G.neighborSet u,(Fintype.card V)^k := sum_le_sum (fun w _ => ih w.val)
      _ = Fintype.card (G.neighborSet u)*(Fintype.card V)^k := by simp
      _ ≤ (Fintype.card V)^(k+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

end GTAll.Quenched
