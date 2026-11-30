import GTAll.RawHistoryEvents
import GTAll.PhysicalCompensation
import Mathlib.Probability.Martingale.Basic

namespace GTAll.ClockQueue
open scoped NNReal
open GTAll.Clocks GTAll.Pairing MeasureTheory Finset Set
variable {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of actual pairings with the specified oriented mark reported by
calendar time t. The stopped prefix contains no artificial completion pair. -/
noncomputable def observedMarkCounts (owner : Fin n → V) (R : V → ℕ)
    (seed : Finset V) (k : ℕ) (t : ℝ≥0) (w : Fin n → ℝ) (e : Fin n × Fin n) : ℝ :=
  if w e.2≤t then ((activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))).count e:ℝ) else 0

theorem measurable_observed_mark_counts (owner : Fin n → V) (R : V → ℕ)
    (seed : Finset V) (k : ℕ) (t : ℝ≥0) : Measurable (observedMarkCounts owner R seed k t) := by
  apply measurable_pi_lambda
  intro e U mU
  let count := fun q : Equiv.Perm (Fin n) => ((activePrefix owner R seed k ∅ (priorityList q)).count e:ℝ)
  apply rank_sections (fun q => {w : Fin n → ℝ | (if w e.2≤(t:ℝ) then count q else 0)∈U})
  intro q
  exact (Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
    (measurable_const (a:=count q)) (measurable_const (a:=(0:ℝ)))) mU

/-- Canonical continuous-time physical filtration on the original independent
clock space for fixed seeds and thresholds. Every reported oriented pair and
its time are visible. Future rings of reserved ends are latent. -/
noncomputable def markedRingFiltration (owner : Fin n → V) (R : V → ℕ)
    (seed : Finset V) (k : ℕ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
  Filtration.natural (observedMarkCounts owner R seed k)
    (fun t => (measurable_observed_mark_counts owner R seed k t).stronglyMeasurable)

theorem observed_mark_counts_adapted (owner : Fin n → V) (R : V → ℕ)
    (seed : Finset V) (k : ℕ) :
    Adapted (markedRingFiltration owner R seed k) (observedMarkCounts owner R seed k) :=
  Filtration.adapted_natural (fun t => (measurable_observed_mark_counts owner R seed k t).stronglyMeasurable)

omit [Nonempty (Fin n)] in
private theorem sum_marks_exact (p : List (Fin n × Fin n)) (w : Fin n → ℝ) (t : ℝ) :
    (∑ e : Fin n × Fin n,if w e.2≤t then (p.count e:ℝ) else 0)=(ringsBy w p t:ℝ) := by
  induction p with
  | nil => simp [ringsBy]
  | cons a p ih =>
    have step (e : Fin n × Fin n) :
        (if w e.2≤t then ((a::p).count e:ℝ) else 0)=
        (if e=a then (if w a.2≤t then (1:ℝ) else 0) else 0)+
        (if w e.2≤t then (p.count e:ℝ) else 0) := by
      by_cases eq : e=a
      · subst e
        by_cases hit : w a.2≤t <;> simp [hit,List.count_cons,add_comm]
      · by_cases hit : w e.2≤t <;> simp [hit,List.count_cons,eq,Ne.symm eq]
    simp_rw [step]
    rw [Finset.sum_add_distrib,ih]
    by_cases hit : w a.2≤t <;> simp [ringsBy,hit,add_comm]

theorem physical_pairing_count_adapted (owner : Fin n → V) (R : V → ℕ)
    (seed : Finset V) (k : ℕ) :
    Adapted (markedRingFiltration owner R seed k)
      (fun (t : ℝ≥0) (w : Fin n → ℝ) =>
        (ringsBy w (activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))) t:ℝ)) := by
  intro t
  have ad := observed_mark_counts_adapted owner R seed k t
  have sum : StronglyMeasurable[markedRingFiltration owner R seed k t]
      (fun w => ∑ e,observedMarkCounts owner R seed k t w e) := by
    apply Measurable.stronglyMeasurable
    exact Finset.measurable_sum _ (fun e _ => (measurable_pi_apply e).comp ad.measurable)
  convert sum using 1
  funext w
  exact (sum_marks_exact _ _ _).symm
end GTAll.ClockQueue
