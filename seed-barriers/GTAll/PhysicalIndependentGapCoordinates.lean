import GTAll.PhysicalExtinctionRankTape
import GTAll.StandardGaps
namespace GTAll.Clocks
open MeasureTheory GTAll.Pairing GTAll.ClockQueue Finset

/-- Number of other residual potential partners, so the physical exponential
rate is this number plus one. -/
def otherPartners {k : ℕ} (i : Fin k) := 2*(k-1-i.val)

theorem original_pair_stage_rate {k : ℕ} (i : Fin k) :
    ((otherPartners i:ℕ):ℝ)+1=(endCount k:ℝ)-1-2*(i.val:ℝ) := by
  have eq : otherPartners i+1+(1+2*i.val)=endCount k := by
    rw [otherPartners,endCount_eq]; omega
  have realEq := congrArg (fun n : ℕ => (n:ℝ)) eq
  push_cast at realEq
  linarith

theorem unstandardize_gap (m : ℕ) :
    MeasurePreserving (fun x : ℝ => x/((m:ℝ)+1)) lifetime (gapLaw m) := by
  let r := (m:ℝ)+1
  have mr : Measurable (fun x : ℝ => x/r) := measurable_id.div_const _
  have h := standard_gap m
  refine ⟨mr,?_⟩
  rw [←h.map_eq,Measure.map_map mr h.measurable]
  have inv : (fun x : ℝ => x/((m:ℝ)+1)) ∘ (fun t : ℝ => ((m:ℝ)+1)*t)=id := by
    funext t;dsimp;field_simp
  rw [inv,Measure.map_id]

noncomputable def physicalGapVector (k : ℕ) (g : WaitTape k) (i : Fin k) :=
  standardized k g i/((otherPartners i:ℝ)+1)

theorem physical_gap_vector_law (k : ℕ) :
    MeasurePreserving (physicalGapVector k) (waitingLaw k)
      (Measure.pi (fun i : Fin k => gapLaw (otherPartners i))) :=
  (measurePreserving_pi (fun _ : Fin k => lifetime) (fun i => gapLaw (otherPartners i))
    (fun i => unstandardize_gap (otherPartners i))).comp (standardized_law k)

private theorem wait_length (k : ℕ) (g : WaitTape k) : (waitList k g).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [waitList,ih]

theorem physical_gap_vector_recovers (k : ℕ) (g : WaitTape k) :
    waitList k g=List.ofFn (physicalGapVector k g) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<k
  · let ix : Fin k := ⟨i,hi⟩
    have h := gap_at k g ix
    simpa [List.getElem?_ofFn,physicalGapVector,hi,original_pair_stage_rate,ix] using h
  · have bound : (waitList k g).length ≤ i := by rw [wait_length]; omega
    simp [List.getElem?_eq_none bound,List.getElem?_ofFn,hi]

/-- Original stopped transcript represented jointly by its endpoint ranks
and independent *unstandardized* physical gaps, one coordinate per pairing.
The number kept is a function only of the rank tape. -/
theorem original_stopped_independent_coordinates {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount k))] (owner : Fin (endCount k) → V)
    (R : V → ℕ) (seed : Finset V) :
    let valid := reserve_valid owner R seed
    let pairs := rankPairs (reserveEnd owner R seed) (addMark owner R seed) valid k ∅ (Function.Embedding.refl _)
    ∃ U : (Fin (endCount k) → ℝ) → RankTape k × (Fin k → ℝ),
      MeasurePreserving U (clockProduct (endCount k))
        ((rankLaw k).prod (Measure.pi (fun i : Fin k => gapLaw (otherPartners i)))) ∧
      ∀ᵐ w ∂clockProduct (endCount k),
        let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort w))
        let marks := pairs (U w).1
        withGaps w 0 p=(marks.zip (List.ofFn (U w).2)).take (stoppedPairCount owner R seed ∅ marks) := by
  intro valid pairs
  obtain ⟨T,law,hist⟩ := original_stopped_rank_and_waits k owner R seed
  let U := (Prod.map id (physicalGapVector k)) ∘ (splitTapes k ∘ T)
  refine ⟨U,((MeasurePreserving.id (rankLaw k)).prod (physical_gap_vector_law k)).comp law,?_⟩
  filter_upwards [hist] with w hw
  let dec := decodeTrace (reserveEnd owner R seed) (addMark owner R seed) valid k ∅ (Function.Embedding.refl _) (T w)
  have sep := decode_separated (reserveEnd owner R seed) (addMark owner R seed) valid k ∅ (Function.Embedding.refl _) (T w)
  have fst : dec.map Prod.fst=pairs (U w).1 := sep.1
  have snd : dec.map Prod.snd=List.ofFn (U w).2 := sep.2.trans (physical_gap_vector_recovers k _)
  have zipId (p : List ((Fin (endCount k) × Fin (endCount k)) × ℝ)) : (p.map Prod.fst).zip (p.map Prod.snd)=p := by
    induction p with
    | nil => rfl
    | cons a p ih => simp [ih]
  have recover : (pairs (U w).1).zip (List.ofFn (U w).2)=dec := by rw [←fst,←snd]; exact zipId dec
  dsimp only
  rw [recover]
  exact hw
end GTAll.Clocks
