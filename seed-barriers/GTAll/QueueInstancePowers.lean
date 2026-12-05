import GTAll.QueueOrdinaryLabels

namespace GTAll.Quenched
open Finset
open Classical
variable {V : Type*} [Fintype V]

private theorem same_universe (W : Type*) (a b : Fintype W) : @Finset.univ W a=@Finset.univ W b :=
  congrArg (fun t : Fintype W => @Finset.univ W t) (Subsingleton.elim a b)

/-- The identity of physical component powers holds for every enumeration
of the component type. Thus it can be transported without reducing the
walk-count decision procedure inside a graph's canonical Fintype. -/
theorem ordinary_power_any_enumeration (r : V → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent]
    (i : Fintype H.ConnectedComponent) (j : ℕ) :
    Finset.sum (@Finset.univ H.ConnectedComponent i) (fun c => ((ordinaryBlock r H c).card:ℝ)^j)=ordinaryPower H j := by
  exact (Finset.sum_congr (same_universe _ i _) (fun _ _ => rfl)).trans (ordinary_blocks_power r H j)

end GTAll.Quenched
