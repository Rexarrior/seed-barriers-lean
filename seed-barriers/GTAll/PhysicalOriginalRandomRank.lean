import GTAll.PhysicalRandomStoppingRank
import GTAll.PhysicalHaltFromPast
namespace GTAll.Clocks
open MeasureTheory GTAll.ClockQueue GTAll.Pairing Finset

/-- Random rank and original graph coupled without conditioning on a future
clock. The joint rank/gap process, with all endpoint ranks revealed initially,
has the compensated count as a martingale up to the actual extinction rank.
The very same tape gives the actual stopped marked transcript at all times. -/
theorem original_random_rank_compensated_count {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V) :
    let n := k+1
    let valid := reserve_valid owner R seed
    let pairs := rankPairs (reserveEnd owner R seed) (addMark owner R seed) valid n ∅ (Function.Embedding.refl _)
    let H := fun r => stoppedPairCount owner R seed ∅ (pairs r)
    let Q := (rankLaw n).prod (waitingVectorLaw n)
    ∃ U : (Fin (endCount n) → ℝ) → RankTape n × (Fin n → ℝ),
      MeasurePreserving U (clockProduct (endCount n)) Q ∧
      Martingale (fun t (p : RankTape n × (Fin n → ℝ)) =>
        ∑ i ∈ univ.filter (fun i : Fin n => i.val<H p.1),netAtRank i t p.2)
        (rankSectionFiltration (fun r => rankCalendarFiltration n (H r))) Q ∧
      ∀ᵐ w ∂clockProduct (endCount n),∀ t : ℝ,
        let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
        readGapPrefix t (((pairs (U w).1).zip (List.ofFn (U w).2)).take (H (U w).1))=
          withGaps w 0 (p.takeWhile (fun e => decide (w e.2≤t))) := by
  intro n valid pairs H Q
  obtain ⟨U,law,agree⟩ := original_stopped_independent_coordinates n owner R seed
  refine ⟨U,law,counting_at_random_physical_rank k H,?_⟩
  filter_upwards [agree] with w hw
  intro t
  dsimp only
  rw [←hw]
  simpa only [sub_zero] using original_absolute_gap_observation w
    (activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))) t 0
end GTAll.Clocks
