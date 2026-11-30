import GTAll.ComponentTime
import GTAll.PhaseEnergy
import GTAll.DelayStatistics
import GTAll.PhysicalExceptional

namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Revealment
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C] [MeasurableSpace Ω]

theorem measurable_field (M : Model V C) (d : V → Ω → ℝ) (md : ∀ u,Measurable (d u))
    (order : List (C × V)) (b : Edges V) (t p α : ℝ) :
    Measurable (fun ω => originalField (withDelay M (fun u => d u ω)) order b t p α) :=
  measurable_full_observation M d md order b t (fun used seen _ =>
    α*∑ c∈univ \ (initial order (∅ : Finset C)).seen, (members M c).card*
      normalizedEntry p (members M c).card (M.slow∩used).card (if c∈seen then 1 else 0))

theorem measurable_phase_field (M : Model V C) (d : V → Ω → ℝ) (md : ∀ u,Measurable (d u))
    (order : List (C × V)) (b : Edges V) (τ p α t w : ℝ) :
    Measurable (fun ω => unitPhase t w (originalField (withDelay M (fun u => d u ω)) order b τ p α)) := by
  let f := fun ω => originalField (withDelay M (fun u => d u ω)) order b τ p α
  have mf : Measurable f := measurable_field M d md order b τ p α
  exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp ((mf.const_mul t).div_const w)).mul_const Complex.I)

private theorem joint_cube_measurable {ι : Type*} [Fintype ι]
    (f : Bits ι → Ω → ℝ) (m : ∀ x,Measurable (f x)) :
    Measurable (fun z : Bits ι × Ω => f z.1 z.2) := by
  have flipped : Measurable (fun z : Ω × Bits ι => f z.2 z.1) :=
    measurable_from_prod_countable (f:=fun z : Ω × Bits ι => f z.2 z.1) m
  exact flipped.comp measurable_swap

omit [Fintype C] in
theorem measurable_cap_failure (M : Model V C) (d : V → Ω → ℝ) (md : ∀ u,Measurable (d u))
    (order : List (C × V)) (t : ℝ) :
    MeasurableSet {z : Bits {e // e∈randomEdges M.slow} × Ω |
      crossesCaps (withDelay M (fun u => d u z.2)) order (liftFree (randomEdges M.slow) z.1) t} := by
  let I := randomEdges M.slow
  let value (used : Finset V) := if M.massCap<used.card ∨ M.serviceCap≤(M.slow∩used).card then (1:ℝ) else 0
  let obs (x : Bits {e // e∈I}) (ω : Ω) := value (labels (fullHistory (withDelay M (fun u => d u ω)) order (liftFree I x) t))
  have mo (x) : Measurable (obs x) := measurable_full_observation M d md order (liftFree I x) t (fun used _ _ => value used)
  have mob : Measurable (fun z : Bits {e // e∈I} × Ω => obs z.1 z.2) := joint_cube_measurable obs mo
  have equal : {z : Bits {e // e∈I} × Ω | crossesCaps (withDelay M (fun u => d u z.2)) order (liftFree I z.1) t} =
      (fun z : Bits {e // e∈I} × Ω => obs z.1 z.2) ⁻¹' {1} := by
    apply Set.ext
    intro z
    let used := labels (fullHistory (withDelay M (fun u => d u z.2)) order (liftFree I z.1) t)
    let bad := M.massCap<used.card ∨ M.serviceCap≤(M.slow∩used).card
    change bad ↔ (if bad then (1:ℝ) else 0)=1
    by_cases badNow : bad <;> simp [badNow]
  rw [equal]; exact mob (measurableSet_singleton 1)

end GTAll.Service
