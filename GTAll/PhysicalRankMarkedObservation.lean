import GTAll.PhysicalMarkedAbsoluteCalendar
import GTAll.PhysicalRandomStoppingRank
import GTAll.PhysicalWeightedRankProcess
namespace GTAll.Clocks
open MeasureTheory Finset Set GTAll.ClockQueue GTAll.Pairing

theorem actual_absolute_marked_calendar {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) [Nonempty (Fin (endCount n))] (owner : Fin (endCount n) → V) (R : V → ℕ) (seed : Finset V) :
    let v := reserve_valid owner R seed
    let pairs := rankPairs (reserveEnd owner R seed) (addMark owner R seed) v n ∅ (Function.Embedding.refl _)
    let len := fun r => complete_rank_pairs_length (reserveEnd owner R seed) (addMark owner R seed) v n ∅ (Function.Embedding.refl _) r
    let H := fun r => stoppedPairCount owner R seed ∅ (pairs r)
    ∃ U : (Fin (endCount n) → ℝ) → RankTape n × (Fin n → ℝ),
      MeasurePreserving U (clockProduct (endCount n)) ((rankLaw n).prod (waitingVectorLaw n)) ∧
      ∀ᵐ w ∂clockProduct (endCount n),
        let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
        p.map (fun e => (e,w e.2))=
          (List.ofFn (fun i : Fin n => ((pairs (U w).1)[i.val]'(by rw [len (U w).1];exact i.isLt),rankFinish (U w).2 i))).take (H (U w).1) := by
  intro v pairs len H
  obtain ⟨U,law,hist⟩ := original_stopped_independent_coordinates n owner R seed
  refine ⟨U,law,?_⟩
  have all : ∀ᵐ p ∂(rankLaw n).prod (waitingVectorLaw n),∀ i,0<p.2 i := by
    apply ae_all_iff.mpr
    intro i
    exact (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ:=rankLaw n) (ν:=waitingVectorLaw n)).ae
      ((coordinate_law (fun j : Fin n => gapLaw (otherPartners j)) i).quasiMeasurePreserving.ae (gap_positive _))
  filter_upwards [hist,law.quasiMeasurePreserving.ae all] with w hw pos
  dsimp only
  rw [←original_marked_dates w _ 0,hw,dated_records_take,marked_dates_from_actual_gap_ranks _ (len _) _ (fun j => (pos j).le)]

noncomputable def rankMarkedCounts {E : Type*} [DecidableEq E] {n : ℕ} (mark : Fin n → E) (H : ℕ)
    (t : NNReal) (w : Fin n → ℝ) (e : E) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => i.val<H),if mark i=e then countAtRank i t w else 0

theorem rank_mark_counts_adapted {E : Type*} [DecidableEq E] {n H : ℕ}
    (mark : Fin n → E) (e : E) : Adapted (rankCalendarFiltration n H) (fun t w => rankMarkedCounts mark H t w e) := by
  intro t
  apply Measurable.stronglyMeasurable
  apply Finset.measurable_sum
  intro i hi
  by_cases yes : mark i=e
  · simp only [if_pos yes]
    exact (physical_rank_observables i (mem_filter.mp hi).2 t).2.2
  · simp only [if_neg yes];exact measurable_const

noncomputable def timestampHit {E : Type*} [DecidableEq E] (t : ℝ) (e : E) (p : E × ℝ) : ℝ :=
  if p.1=e ∧ p.2≤t then 1 else 0

theorem actual_list_mark_sum {n : ℕ} (p : List (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (e : Fin n × Fin n) (t : ℝ) :
    ((p.map (fun a => (a,w a))).map (timestampHit t e)).sum = if w e≤t then (p.count e:ℝ) else 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases same : a=e
    · subst a;by_cases reported : w e≤t <;> simp [timestampHit,reported,List.count_cons,add_comm]
    · by_cases reported : w e≤t <;> simp [timestampHit,same,Ne.symm same,reported,List.count_cons]

theorem calendar_list_mark_sum {E : Type*} [DecidableEq E] {n : ℕ} (mark : Fin n → E) (h : ℕ)
    (t : NNReal) (w : Fin n → ℝ) (e : E) :
    (((List.ofFn (fun i => (mark i,rankFinish w i))).take h).map (timestampHit t e)).sum=
    rankMarkedCounts mark h t w e := by
  rw [List.map_take,List.map_ofFn,List.sum_take_ofFn]
  apply sum_congr rfl
  intro i _
  by_cases eq : mark i=e <;> simp [timestampHit,countAtRank,eq,Function.comp_def]
end GTAll.Clocks
