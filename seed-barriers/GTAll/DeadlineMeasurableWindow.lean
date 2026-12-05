import GTAll.DeadlineOriginalWindow
import GTAll.DelayStatistics

namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment
open Classical
variable {V C Ω : Type*} [Fintype V] [LinearOrder V] [DecidableEq C] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private theorem deadline_mass_labels (M : Model V C) (g : Geometry M) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (b : Edges V) (t : ℝ) :
    (labels (fullState M order b t).history).card=(fullState M order b t).history.length := by
  let N := Fintype.card V
  let A := through (withCaps M N (N+1)) t
  let s := initial order (∅ : Finset C)
  let qs := bundles A ∅ ∅ b (N+1) s
  have geo : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have good : Valid A s := initial_valid A order ∅ uniq fixed
  have unique := (valid_prefix A geo ∅ ∅ b (N+1) s good qs List.prefix_rfl).unique
  have appEq : appendBundle A=appendBundle M := rfl
  rw [appEq] at unique
  change (labels (qs.foldl (appendBundle M) s).history).card=_
  rw [labels,List.toFinset_card_of_nodup unique,List.length_map]
  rfl

private theorem joined_real_measurable {I : Type*} [Fintype I] (f : Bits I → Ω → ℝ)
    (each : ∀ x,Measurable (f x)) : Measurable (fun z : Bits I × Ω => f z.1 z.2) := by
  have flipped : Measurable (fun z : Ω × Bits I => f z.2 z.1) :=
    measurable_from_prod_countable (f:=fun z : Ω × Bits I => f z.2 z.1) each
  exact flipped.comp measurable_swap

set_option maxHeartbeats 280000 in
/-- The failure of the joint rank-and-mass window at a real deadline is
measurable under the original free bits and measurable vertex durations. -/
theorem measurable_deadline_failure (M : Model V C) (g : Geometry M)
    (d : V → Ω → ℝ) (md : ∀ v,Measurable (d v)) (order : List (C × V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (t : ℝ) (l u K cap : ℕ) :
    let I := randomEdges M.slow
    let st (z : Bits ↥I × Ω) := fullState (withDelay M (fun v => d v z.2)) order (liftFree I z.1) t
    MeasurableSet {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)} := by
  let I := randomEdges M.slow
  let st (z : Bits ↥I × Ω) := fullState (withDelay M (fun v => d v z.2)) order (liftFree I z.1) t
  let val (used : Finset V) (_ : Finset C) (h : ℕ) : ℝ := if l≤h ∧ h<u ∧ u<K ∧ used.card≤cap then 0 else 1
  let obs (z : Bits ↥I × Ω) := val (labels (st z).history) (st z).seen (st z).services
  have each (b : Bits ↥I) : Measurable (fun ω => obs (b,ω)) := measurable_full_observation (Ω:=Ω) M d md order (liftFree I b) t val
  have mo : Measurable obs := joined_real_measurable (fun b ω => obs (b,ω)) each
  have eq (z : Bits ↥I × Ω) : (labels (st z).history).card=(st z).history.length :=
    deadline_mass_labels (withDelay M (fun v => d v z.2)) ⟨g.slow,g.walk_mem,g.walk_nodup⟩ order uniq fixed (liftFree I z.1) t
  change MeasurableSet {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}
  have sets : {z | ¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)}=obs ⁻¹' {1} := by
    ext z
    change (¬(l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap)) ↔
      (if l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (labels (st z).history).card≤cap then (0:ℝ) else 1)=1
    rw [eq]
    let ok := l≤(st z).services ∧ (st z).services<u ∧ u<K ∧ (st z).history.length≤cap
    change (¬ok) ↔ (if ok then (0:ℝ) else 1)=1
    by_cases yes : ok <;> simp [yes]
  rw [sets]
  exact mo (measurableSet_singleton _)

end GTAll.Service
