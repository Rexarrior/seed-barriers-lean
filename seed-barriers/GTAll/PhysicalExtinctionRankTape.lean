import GTAll.TraceDecode
namespace GTAll.Clocks
open MeasureTheory GTAll.Pairing GTAll.ClockQueue Finset
variable {E V : Type*} [DecidableEq E] [Fintype V] [DecidableEq V]

noncomputable def stoppedPairCount (owner : E → V) (R : V → ℕ) (seed : Finset V) :
    Finset E → List (E × E) → ℕ
  | _,[] => 0
  | b,e::p => if owner e.1∈active owner R seed b then
      stoppedPairCount owner R seed (insert e.2 b) p+1 else 0

theorem stopped_records_take_rank (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (b : Finset E) (p : List ((E × E) × ℝ)) :
    stopRecords owner R seed b p=p.take (stoppedPairCount owner R seed b (p.map Prod.fst)) := by
  induction p generalizing b with
  | nil => rfl
  | cons e p ih =>
    by_cases alive : owner e.1.1∈active owner R seed b
    · simp [stopRecords,stoppedPairCount,alive,ih]
    · simp [stopRecords,stoppedPairCount,alive]

/-- For fixed seeds and thresholds, revealing all endpoint ranks in advance
fixes the extinction rank but leaves the entire physical waiting tape at its
original product law. The same transformed sample encodes the stopped records. -/
theorem original_stopped_rank_and_waits (k : ℕ) [Nonempty (Fin (endCount k))]
    (owner : Fin (endCount k) → V) (R : V → ℕ) (seed : Finset V) :
    let valid := reserve_valid owner R seed
    let reserve := reserveEnd owner R seed
    let update := addMark owner R seed
    let labels := Function.Embedding.refl (Fin (endCount k))
    let pairs := rankPairs reserve update valid k ∅ labels
    let dec := decodeTrace reserve update valid k ∅ labels
    ∃ T : (Fin (endCount k) → ℝ) → TimeTrace k,
      MeasurePreserving (splitTapes k ∘ T) (clockProduct (endCount k)) ((rankLaw k).prod (waitingLaw k)) ∧
      ∀ᵐ w ∂clockProduct (endCount k),
        let l := priorityList (Tuple.sort w)
        let h := stoppedPairCount owner R seed ∅ (pairs (ranksOf k (T w)))
        withGaps w 0 (activePrefix owner R seed k ∅ l)=(dec (T w)).take h := by
  intro valid reserve update labels pairs dec
  obtain ⟨T,law,actual⟩ := physical_transcript_law k owner R seed
  refine ⟨T,(split_law k).comp law,?_⟩
  filter_upwards [actual] with w hw
  have sep := (decode_separated reserve update valid k ∅ labels (T w)).1
  have count := stopped_records_take_rank owner R seed ∅ (dec (T w))
  change (dec (T w)).map Prod.fst=pairs (ranksOf k (T w)) at sep
  rw [sep] at count
  exact hw.2.symm.trans count
end GTAll.Clocks
