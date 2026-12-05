import GTAll.DeadlineRankAdmissionLaw
import GTAll.DeadlineAdmittedState
import GTAll.DeadlineSliceTransfer
import GTAll.DeadlineMeasurableWindow

namespace GTAll.Service
local instance (priority := 2000) jointRankFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
open Finset MeasureTheory GTAll.Clocks GTAll.Revealment
open Classical

attribute [local irreducible] fullState withDelay liftFree

/-- Transfer of the fixed-duration failure budget to the genuine joint
observable. The two clock exceptions are evaluated on the same original
product law as the actual services and total mass. -/
theorem joint_physical_rank_budget {C : Type*} [DecidableEq C] {n : ℕ}
    (M : Model (Fin n) C) (g : Geometry M) (order : List (C × Fin n))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ z∈order,M.component z.2=some z.1)
    (nod : M.deadline=none) (mc : M.massCap=n) (sc : M.serviceCap=n+1)
    (l u K cap : ℕ) (lu : l≤u) (up : 0<u) (uK : u<K) (uf : u≤n+1)
    (τ : ℝ) (ψ : ℕ → ℝ) (a m U e δ : ℝ) (δn : 0≤δ)
    (low : ∀ i<u,m≤ψ i) (vL : prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U)
    (vU : prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U)
    (left : prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ)
    (right : τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U))
    (B : Measure (Bits ↥(randomEdges M.slow))) [IsProbabilityMeasure B] :
    let I := randomEdges M.slow
    let P := B.prod (clockProduct n)
    let st (z : Bits ↥I × (Fin n → ℝ)) := fullState (withDelay M z.2) order (liftFree I z.1) τ
    (∀ d : Fin n → ℝ,B.real {b | ¬physicalRankTest (withDelay M d) (liftFree I b) order u u cap ψ a}≤δ) →
    P.real {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}≤
      δ+P.real {z | z.2∈physicalEndpointException M (liftFree I z.1) order u l ψ a m U e ∨
                     z.2∈physicalEndpointException M (liftFree I z.1) order u u ψ a m U e} := by
  let I := randomEdges M.slow
  let Ω := Bits ↥I × (Fin n → ℝ)
  let st (z : Ω) := fullState (withDelay M z.2) order (liftFree I z.1) τ
  let D := {z : Ω | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}
  let E := {z : Ω | z.2∈physicalEndpointException M (liftFree I z.1) order u l ψ a m U e ∨
                     z.2∈physicalEndpointException M (liftFree I z.1) order u u ψ a m U e}
  let G (d : Fin n → ℝ) := {b : Bits ↥I | ¬physicalRankTest (withDelay M d) (liftFree I b) order u u cap ψ a}
  dsimp only
  intro bound
  have meas : MeasurableSet D := measurable_deadline_failure (Ω:=Fin n → ℝ) M g (fun v (d : Fin n → ℝ) => d v) (fun v => measurable_pi_apply v) order uniq fixed τ l u K cap
  apply joint_failure_from_slices B (clockProduct n) D E meas G δn (.of_forall bound)
  filter_upwards [rank_tests_admit_ae M g order fixed nod l u cap uf τ ψ a m U e low vL vU left right] with d admitRank
  intro b fail no test
  exact fail (admitted_original_state M nod mc sc (liftFree I b) order l u K cap lu up uK τ ψ a m U e d
    (admitRank b test) (fun h => no (Or.inl h)) (fun h => no (Or.inr h)))

end GTAll.Service
