import GTAll.OrdinaryPowerSums
import GTAll.ServiceGraph

namespace GTAll.Quenched
open Finset GTAll.Service
open Classical
variable {V : Type*} [Fintype V]

/-- Actual ambient vertex labels of one component of the threshold-one induced graph. -/
noncomputable def ordinaryBlock (r : V → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent]
    (c : H.ConnectedComponent) : Finset V :=
  (univ.filter (fun v : Ordinary r => H.connectedComponentMk v=c)).map ⟨Subtype.val,Subtype.val_injective⟩

theorem ordinary_blocks_disjoint (r : V → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent]
    (c k : H.ConnectedComponent) (ne : c≠k) : Disjoint (ordinaryBlock r H c) (ordinaryBlock r H k) := by
  apply disjoint_left.mpr
  intro v hc hk
  obtain ⟨x,hx,ex⟩ := mem_map.mp hc
  obtain ⟨y,hy,ey⟩ := mem_map.mp hk
  have same : x=y := Subtype.ext (ex.trans ey.symm)
  subst y
  exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private theorem all_labels (W : Type*) (i j : Fintype W) : @Finset.univ W i=@Finset.univ W j :=
  congrArg (fun k : Fintype W => @Finset.univ W k) (Subsingleton.elim i j)

private theorem all_fiber_labels (W : Type*) (i j : Fintype W) (P : W → Prop) (a b : DecidablePred P) :
    @Finset.filter W P a (@Finset.univ W i)=@Finset.filter W P b (@Finset.univ W j) := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim a b
  rfl

/-- Every component size is counted in the original ambient labels with precisely
the multiplicity appearing in S_j, including cyclic components. -/
theorem ordinary_blocks_power (r : V → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent]
    (j : ℕ) : (∑ c : H.ConnectedComponent,((ordinaryBlock r H c).card:ℝ)^j)=ordinaryPower H j := by
  unfold ordinaryPower
  refine sum_congr (all_labels _ _ _) ?_
  intro c _
  let T := univ.filter (fun v : Ordinary r => H.connectedComponentMk v=c)
  have eq : (ordinaryBlock r H c).card=T.card := card_map (s:=T) ⟨Subtype.val,Subtype.val_injective⟩
  refine congrArg (fun t : ℕ => (t:ℝ)^j) (eq.trans ?_)
  exact congrArg Finset.card (all_fiber_labels _ _ _ (fun v : Ordinary r => H.connectedComponentMk v=c) _ _)

end GTAll.Quenched
