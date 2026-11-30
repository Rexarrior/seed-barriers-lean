import GTAll.ConditionalPhysicalTower
import Mathlib.Data.Finset.Sort

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical

/-- Reindex a predictable paid-service sum by its strictly increasing
    list of actual nonordinary extra ranks, retaining all intermediate
    common and stopped slots in the original record. -/
theorem order_paid_sum (k : ℕ) (live : Fin k → Bool) (v : Fin k → ℝ) :
    let I := univ.filter (fun j => live j=true)
    (∑ j,if live j then v j else 0) = ∑ t : Fin I.card,v (I.orderEmbOfFin rfl t) := by
  let I := univ.filter (fun j => live j=true)
  change (∑ j,if live j then v j else 0) = ∑ t : Fin I.card,v (I.orderEmbOfFin rfl t)
  calc
    _ = ∑ i∈I,v i := by rw [Finset.sum_filter]
    _ = ∑ i∈univ.map (I.orderEmbOfFin rfl).toEmbedding,v i := by rw [map_orderEmbOfFin_univ]
    _ = _ := by rw [sum_map]; rfl

variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- The number of paid chronological slots is exactly J' at the cap;
    no switch-on or successful-upper hypothesis is needed. -/
theorem paid_slot_count (M : Model V C) (s : State V C) (t : ℝ) (e : Sym2 V) (x : Edges V) :
    let tag j := physicalRecord M s e j t x
    (univ.filter (fun i : Fin M.serviceCap => (extraSlot M s e (tag i.val)).isSome=true)).card =
      paidRank M s (tag M.serviceCap) := by
  let tag j := physicalRecord M s e j t x
  let J j : ℝ := paidRank M s (tag j)
  let used (j : ℕ) := (extraSlot M s e (tag j)).isSome
  have initialUpper : (physicalRecord M s e 0 t x).upper=[] := rfl
  have start : J 0=0 := by simp [J,paidRank,extraRank,tag,initialUpper]
  have telesc := physical_telescope M.serviceCap J (fun j => if used j then (1:ℝ) else 0)
    start (fun i _ => paid_rank_increment M s t e i x)
  have size : ((univ.filter (fun i : Fin M.serviceCap => used i.val=true)).card:ℝ)=
      ∑ i : Fin M.serviceCap,if used i.val then (1:ℝ) else 0 := by
    rw [←sum_filter]; simp
  change (univ.filter (fun i : Fin M.serviceCap => used i.val=true)).card=paidRank M s (tag M.serviceCap)
  exact (Nat.cast_inj (R:=ℝ)).mp (size.trans telesc)

end GTAll.Service
