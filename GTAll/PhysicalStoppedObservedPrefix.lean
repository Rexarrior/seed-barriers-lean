import GTAll.PhysicalHistorySurvivalAtom
import GTAll.ObservedTranscript
namespace GTAll.Clocks
open MeasureTheory GTAll.ClockQueue GTAll.Pairing Finset Set

/-- Censoring absolute original clock times and censoring the interarrival
tape at the same calendar horizon give exactly the same observed records. -/
theorem original_absolute_gap_observation {E : Type*} (w : E → ℝ) (p : List (E × E)) (t u : ℝ) :
    readGapPrefix (t-u) (withGaps w u p)=
      withGaps w u (p.takeWhile (fun e => decide (w e.2≤t))) := by
  induction p generalizing u with
  | nil => rfl
  | cons e l ih =>
    have sub : w e.2-u≤t-u ↔ w e.2≤t := sub_le_sub_iff_right u
    have adjust : (t-u)-(w e.2-u)=t-w e.2 := by ring
    by_cases hit : w e.2≤t
    · simp [withGaps,readGapPrefix,hit,sub.mpr hit,adjust,ih]
    · simp [withGaps,readGapPrefix,hit,mt sub.mp hit]

/-- A single law-preserving map identifies the actual stopped marked history
at every deterministic time simultaneously, including any exact jump time. -/
theorem original_stopped_marked_histories {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount k))] (owner : Fin (endCount k) → V)
    (R : V → ℕ) (seed : Finset V) :
    let reserve := reserveEnd owner R seed
    let update := addMark owner R seed
    let dec := decodeTrace reserve update (reserve_valid owner R seed) k ∅ (Function.Embedding.refl _)
    ∃ T : (Fin (endCount k) → ℝ) → TimeTrace k,
      MeasurePreserving T (clockProduct (endCount k)) (traceLaw k) ∧
      ∀ᵐ w ∂clockProduct (endCount k),∀ t : ℝ,
        let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
        readGapPrefix t (stopRecords owner R seed ∅ (dec (T w)))=
          withGaps w 0 (p.takeWhile (fun e => decide (w e.2≤t))) := by
  obtain ⟨T,law,hist⟩ := physical_transcript_law k owner R seed
  refine ⟨T,law,?_⟩
  filter_upwards [hist] with w hw
  intro t
  dsimp only
  rw [hw.2]
  simpa only [sub_zero] using original_absolute_gap_observation w
    (activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))) t 0
end GTAll.Clocks
