import GTAll.DeadlineObserverFuel
import GTAll.DeadlineAdmissionTransfer
import GTAll.ClockDistinct

namespace GTAll.Service
local instance (priority := 2000) admitLawFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
open Finset MeasureTheory GTAll.Clocks GTAll.Revealment
open Classical

/-- At almost every numerical duration vector the rank test suffices
simultaneously for every free edge configuration. This is the direction
needed to integrate at fixed delays without conditioning a clock on itself. -/
theorem rank_tests_admit_ae {C : Type*} [DecidableEq C] {n : ℕ}
    (M : Model (Fin n) C) (g : Geometry M) (order : List (C × Fin n))
    (fixed : ∀ a∈order,M.component a.2=some a.1) (nod : M.deadline=none)
    (l u cap : ℕ) (uf : u≤n+1) (τ : ℝ) (ψ : ℕ → ℝ) (a m U e : ℝ)
    (low : ∀ i<u,m≤ψ i) (vL : prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U)
    (vU : prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U)
    (left : prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ)
    (right : τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U)) :
    let I := randomEdges M.slow
    ∀ᵐ d ∂clockProduct n,∀ b : Bits ↥I,
      physicalRankTest (withDelay M d) (liftFree I b) order u u cap ψ a →
      windowAdmitted M (liftFree I b) order (n+1) l u cap τ ψ a m U e d := by
  let I := randomEdges M.slow
  apply ae_all_iff.mpr
  intro b
  have del : ∀ᵐ d ∂clockProduct n,∀ i,0<d i := clocks_positive n
  filter_upwards [del,actual_queues_imply_window_admission M g (liftFree I b) order fixed nod
    (n+1) l u cap uf τ ψ a m U e low vL vU left right] with d pos hd
  intro test
  have full := (physical_rank_fuel_iff (withDelay M d) (liftFree I b) order u (n+1) cap uf ψ a).mpr test
  exact hd (fun v _ => (pos v).le) full.1 full.2.1 full.2.2

end GTAll.Service
