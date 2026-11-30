import GTAll.PhysicalIndependentGapCoordinates
import GTAll.PhysicalRankCalendarFiltration
import GTAll.TranscriptTime
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue

def datedRecords {A : Type*} : ℝ → List (A × ℝ) → List (A × ℝ)
  | _,[] => []
  | u,(a,d)::rest => (a,u+d)::datedRecords (u+d) rest

theorem original_marked_dates {E : Type*} (w : E → ℝ) (p : List (E × E)) (u : ℝ) :
    datedRecords u (withGaps w u p)=p.map (fun e => (e,w e.2)) := by
  induction p generalizing u with
  | nil => rfl
  | cons a p ih => simp [withGaps,datedRecords,ih]

theorem dated_records_take {A : Type*} (p : List (A × ℝ)) (j : ℕ) (u : ℝ) :
    datedRecords u (p.take j)=(datedRecords u p).take j := by
  induction p generalizing j u with
  | nil => simp [datedRecords]
  | cons a p ih => cases j <;> simp [datedRecords,ih]

theorem dated_records_length {A : Type*} (p : List (A × ℝ)) (u : ℝ) :
    (datedRecords u p).length=p.length := by
  induction p generalizing u with
  | nil => rfl
  | cons a p ih => simp [datedRecords,ih]

theorem dated_records_index {A : Type*} (p : List (A × ℝ)) (u : ℝ) (i : ℕ) (hi : i<p.length) :
    (datedRecords u p)[i]'(by rwa [dated_records_length]) =
      (p[i].1,u+((p.map Prod.snd).take (i+1)).sum) := by
  induction p generalizing u i with
  | nil => simp at hi
  | cons a p ih =>
    cases i with
    | zero => simp [datedRecords]
    | succ i =>
      have ok : i<p.length := by simpa using hi
      simpa [datedRecords,add_assoc] using ih (u+a.2) i ok

theorem finish_from_prefix_sum {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (pos : ∀ a,0≤w a) :
    ((List.ofFn w).take (i.val+1)).sum=rankFinish w i := by
  rw [List.sum_take_ofFn]
  have eq : univ.filter (fun a : Fin n => a.val < i.val+1)=insert i (Iio i) := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_Iio,Fin.ext_iff]
    change b.val < i.val+1 ↔ b.val=i.val ∨ b.val < i.val
    omega
  rw [eq,sum_insert (by simp)]
  simp only [rankFinish,rankEntry,max_eq_right (pos _),add_comm]

theorem complete_rank_pairs_length {E Y : Type*} [Fintype E] [DecidableEq E] (reserve : Y → Finset E → E)
    (update : Y → E → E → Y) (valid : ∀ h R,R.Nonempty → reserve h R∈R)
    (n : ℕ) (s : Y) (labels : Fin (endCount n) ↪ E) (r : RankTape n) :
    (rankPairs reserve update valid n s labels r).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [rankPairs,List.length_cons,ih]

theorem marked_dates_from_actual_gap_ranks {A : Type*} {n : ℕ} (marks : List A) (len : marks.length=n)
    (w : Fin n → ℝ) (pos : ∀ i,0≤w i) :
    datedRecords 0 (marks.zip (List.ofFn w))=
      List.ofFn (fun i : Fin n => (marks[i.val]'(len ▸ i.isLt),rankFinish w i)) := by
  apply List.ext_getElem
  · simp [dated_records_length,len]
  intro i hi _
  have ok : i<(marks.zip (List.ofFn w)).length := by rwa [dated_records_length] at hi
  have bound : i<n := by simpa [len] using ok
  let j : Fin n := ⟨i,bound⟩
  have snd : (marks.zip (List.ofFn w)).map Prod.snd=List.ofFn w := by simp [List.map_snd_zip,len]
  rw [dated_records_index _ _ _ ok,snd,List.getElem_ofFn,List.getElem_zip]
  simp only [zero_add,List.getElem_ofFn]
  exact congrArg (Prod.mk _) (finish_from_prefix_sum w j pos)
end GTAll.Clocks
