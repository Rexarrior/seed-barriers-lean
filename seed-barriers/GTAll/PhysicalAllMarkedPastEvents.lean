import GTAll.PhysicalNaturalFiltrationDescent
import GTAll.PhysicalRankMarkedObservation
namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.Pairing GTAll.ClockQueue

theorem finite_section_real_observations {I Y Ω : Type*} [Preorder I] [MeasurableSpace Y] [Finite Y]
    [MeasurableSingletonClass Y] [m : MeasurableSpace Ω] (F : Y → Filtration I m)
    (Z : Y → I → Ω → ℝ) (ad : ∀ y,Adapted (F y) (Z y)) :
    Adapted (rankSectionFiltration F) (fun t (p : Y × Ω) => Z p.1 t p.2) := by
  intro t
  have m : Measurable (fun p : Ω × Y => Z p.2 t p.1) := measurable_from_prod_countable
    (fun y => ((ad y t).mono ((F y).le t)).measurable)
  apply Measurable.stronglyMeasurable
  intro A hA
  exact ⟨(m.comp measurable_swap) hA,fun y => (ad y t).measurable hA⟩

theorem original_marked_past_on_joint_calendar {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) [Nonempty (Fin (endCount n))] (owner : Fin (endCount n) → V) (R : V → ℕ) (seed : Finset V) :
    let valid := reserve_valid owner R seed
    let pairs := rankPairs (reserveEnd owner R seed) (addMark owner R seed) valid n ∅ (Function.Embedding.refl _)
    let len := fun r => complete_rank_pairs_length (reserveEnd owner R seed) (addMark owner R seed) valid n ∅ (Function.Embedding.refl _) r
    let mark := fun r (i : Fin n) => (pairs r)[i.val]'(by rw [len r];exact i.isLt)
    let H := fun r => stoppedPairCount owner R seed ∅ (pairs r)
    let L := rankSectionFiltration (fun r => rankCalendarFiltration n (H r))
    ∃ U : (Fin (endCount n) → ℝ) → RankTape n × (Fin n → ℝ),
      MeasurePreserving U (clockProduct (endCount n)) ((rankLaw n).prod (waitingVectorLaw n)) ∧
      (∀ᵐ w ∂clockProduct (endCount n),
        let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
        p.map (fun e => (e,w e.2))=(List.ofFn (fun i => (mark (U w).1 i,rankFinish (U w).2 i))).take (H (U w).1)) ∧
      ∀ t E,MeasurableSet[markedRingFiltration owner R seed n t] E →
        ∃ B,MeasurableSet[L t] B ∧ E=ᵐ[clockProduct (endCount n)] U ⁻¹' B := by
  intro valid pairs len mark H L
  obtain ⟨U,law,records⟩ := actual_absolute_marked_calendar n owner R seed
  refine ⟨U,law,records,?_⟩
  let seen := fun (t : NNReal) (p : RankTape n × (Fin n → ℝ)) => rankMarkedCounts (mark p.1) (H p.1) t p.2
  have adapted : Adapted L seen := by
    intro t
    apply Measurable.stronglyMeasurable
    apply @measurable_pi_lambda _ _ _ (L t) _ (seen t)
    intro e
    exact (finite_section_real_observations (fun r => rankCalendarFiltration n (H r))
      (fun r t w => rankMarkedCounts (mark r) (H r) t w e) (fun r => rank_mark_counts_adapted (mark r) e) t).measurable
  have agree (t) : observedMarkCounts owner R seed n t=ᵐ[clockProduct (endCount n)] seen t ∘ U := by
    filter_upwards [records] with w eq
    funext e
    let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
    have calcId := congrArg (fun l : List ((Fin (endCount n) × Fin (endCount n)) × ℝ) => (l.map (timestampHit t e)).sum) eq
    exact (actual_list_mark_sum p (fun a => w a.2) e t).symm.trans
      (calcId.trans (calendar_list_mark_sum (mark (U w).1) (H (U w).1) t (U w).2 e))
  intro t E past
  exact observed_natural_past_representation _ U L (observedMarkCounts owner R seed n) seen
    (fun v => (measurable_observed_mark_counts owner R seed n v).stronglyMeasurable) adapted agree t past
end GTAll.Clocks
