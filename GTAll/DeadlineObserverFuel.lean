import GTAll.DeadlineProfileBridge

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- A successful test through u services is identical for any observer fuel
f ≥ u. Therefore the iid rectangle only needs u ordinary-column rows. -/
theorem physical_rank_fuel_iff (M : Model V C) (b : Edges V) (order : List (C × V))
    (u f cap : ℕ) (uf : u≤f) (ψ : ℕ → ℝ) (a : ℝ) :
    physicalRankTest M b order f u cap ψ a ↔ physicalRankTest M b order u u cap ψ a := by
  let s := initial order (∅ : Finset C)
  let xs := bundles M ∅ ∅ b f s
  let ys := bundles M ∅ ∅ b u s
  have pre : ys=xs.take u := trace_cut_fuel M ∅ ∅ b s f u uf
  have eq : ys.take u=xs.take u := by rw [pre,List.take_take,min_self]
  have len : ys.length=min u xs.length := by rw [pre,List.length_take]
  unfold physicalRankTest
  change (u≤xs.length ∧ _ ∧ _) ↔ (u≤ys.length ∧ _ ∧ _)
  change (u≤xs.length ∧ ((xs.take u).foldl (appendBundle M) s).history.length≤cap ∧ _) ↔
    (u≤ys.length ∧ ((ys.take u).foldl (appendBundle M) s).history.length≤cap ∧ _)
  rw [eq,len]
  simp

end GTAll.Service
