import GTAll.DeadlineMeasurableWindow

namespace GTAll.Service
open MeasureTheory GTAll.Revealment

/-- The measurable complement of joint physical failure gives exactly the
paper's success-probability direction, with both strict and nonstrict service
conditions and full original mass. Applies to any probability law on these observations. -/
theorem physical_success_from_failure {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]
    (M : Model V C) (geo : Geometry M) (d : V → Ω → ℝ) (md : ∀ v,Measurable (d v))
    (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (τ : ℝ) (l u K cap : ℕ) (P : Measure (Bits ↥(randomEdges M.slow) × Ω)) [IsProbabilityMeasure P] (η : ℝ) :
    let I := randomEdges M.slow
    let st (z : Bits ↥I × Ω) := fullState (withDelay M (fun v => d v z.2)) order (liftFree I z.1) τ
    (P.real {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}≤η) ↔
      1-η≤P.real {z | l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap} := by
  let I := randomEdges M.slow
  let st (z : Bits ↥I × Ω) := fullState (withDelay M (fun v => d v z.2)) order (liftFree I z.1) τ
  let E := {z | l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap}
  have fail : MeasurableSet Eᶜ := measurable_deadline_failure M geo d md order uniq fixed τ l u K cap
  have ok : MeasurableSet E := by simpa only [compl_compl] using fail.compl
  change P.real Eᶜ≤η ↔ 1-η≤P.real E
  rw [measureReal_compl ok,measureReal_univ_eq_one]
  constructor <;> intro h <;> linarith only [h]

end GTAll.Service
