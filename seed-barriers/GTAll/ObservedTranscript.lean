import GTAll.PhysicalTranscript

namespace GTAll.Clocks

open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue
variable {E V : Type*} [DecidableEq E] [Fintype V] [DecidableEq V]

def stopRecords (owner : E → V) (R : V → ℕ) (seed : Finset V) :
    Finset E → List ((E × E) × ℝ) → List ((E × E) × ℝ)
  | _,[] => []
  | b,e::p => if owner e.1.1∈active owner R seed b then
      e::stopRecords owner R seed (insert e.1.2 b) p else []

theorem stop_records_exact [Nonempty E] (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (time : E → ℝ) (k : ℕ) (b : Finset E) (l : List E) (u : ℝ) :
    stopRecords owner R seed b (withGaps time u (schedule (reserveEnd owner R seed) (addMark owner R seed) k b l))=
    withGaps time u (activePrefix owner R seed k b l) := by
  induction k generalizing b l u with
  | zero => rfl
  | succ k ih =>
    let r := reserveEnd owner R seed b l.toFinset
    by_cases live : owner r∈active owner R seed b
    · cases eq : l.erase r with
      | nil => simp [schedule,activePrefix,r,show reserveEnd owner R seed b l.toFinset=r from rfl,eq,live,withGaps,stopRecords]
      | cons w p =>
        change stopRecords owner R seed b (withGaps time u (match l.erase r with | [] => [] | v::q => (r,v)::schedule _ _ k (addMark owner R seed b r v) q))=_
        rw [eq]
        simp only [withGaps,stopRecords,live,if_true,addMark]
        rw [ih]
        simp only [activePrefix,show reserveEnd owner R seed b l.toFinset=r from rfl,live,if_true,eq,withGaps]
    · cases eq : l.erase r with
      | nil => simp [schedule,activePrefix,show reserveEnd owner R seed b l.toFinset=r from rfl,eq,live,withGaps,stopRecords]
      | cons w p => simp [schedule,activePrefix,show reserveEnd owner R seed b l.toFinset=r from rfl,eq,live,withGaps,stopRecords]

/-- Coupling on the original half-end array: the product trace simultaneously
    decodes to the complete greedy pairing with all its real waiting gaps and,
    by deleting the tail at the first inactive reservation, its actual stopped history. -/
theorem physical_transcript_law (k : ℕ) [Nonempty (Fin (endCount k))] (owner : Fin (endCount k) → V)
    (R : V → ℕ) (seed : Finset V) :
    let reserve := reserveEnd owner R seed
    let update := addMark owner R seed
    let dec := decodeTrace reserve update (reserve_valid owner R seed) k ∅ (Function.Embedding.refl _)
    ∃ T : (Fin (endCount k) → ℝ) → TimeTrace k,
      MeasurePreserving T (clockProduct (endCount k)) (traceLaw k) ∧
      ∀ᵐ w ∂clockProduct (endCount k),
        let l := priorityList (Tuple.sort w)
        dec (T w)=withGaps w 0 (schedule reserve update k ∅ l) ∧
        stopRecords owner R seed ∅ (dec (T w))=withGaps w 0 (activePrefix owner R seed k ∅ l) := by
  let reserve := reserveEnd owner R seed
  let update := addMark owner R seed
  let valid := reserve_valid owner R seed
  let labels := Function.Embedding.refl (Fin (endCount k))
  let tree := globalTree reserve update valid k ∅ labels
  refine ⟨runTree k tree,adaptive_trace_law k tree,?_⟩
  filter_upwards [clocks_injective (endCount k)] with w inj
  let l := priorityList (Tuple.sort w)
  have order : l∈orders (population labels) := by
    have base : population labels=univ := by ext; simp [population,labels]
    rw [base,←list_orders]; exact mem_image_of_mem _ (mem_univ _)
  have sorted : l.Pairwise (fun i j => w i≤w j) := List.pairwise_ofFn.mpr (fun _ _ hij => Tuple.monotone_sort w hij.le)
  have matchT := trace_matches_schedule reserve update valid w inj k ∅ labels l order sorted 0
  have eq : decodeTrace reserve update valid k ∅ labels (runTree k tree w)=withGaps w 0 (schedule reserve update k ∅ l) := by
    simpa [labels,tree] using matchT
  exact ⟨eq,eq ▸ stop_records_exact owner R seed w k ∅ l 0⟩

end GTAll.Clocks
