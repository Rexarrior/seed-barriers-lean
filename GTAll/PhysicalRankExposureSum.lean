import GTAll.PhysicalExposureTelescoping
import GTAll.PhysicalQuadraticPaths
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue

noncomputable def calendarCost (F : ℝ → ℝ) (t : ℝ) : ℝ → ℝ → List ℝ → ℝ
  | _,_,[] => 0
  | start,b,d::ds => b*(F (min t d)-F (min t start))+calendarCost F t d (b-2) ds

def lastDate (u : ℝ) (l : List ℝ) := l.foldl (fun _ x => x) u

theorem stage_exposure_is_calendar_cost {E : Type*} (w : E → ℝ) (p : List (E × E)) (t u b : ℝ)
    {g F : ℝ → ℝ} (cg : Continuous g) (df : ∀ x,HasDerivAt F (g x) x) :
    stageExposureSum w g t u b p=calendarCost F t u b (p.map (fun e => w e.2)) := by
  induction p generalizing u b with
  | nil => rfl
  | cons a p ih =>
    rw [stageExposureSum,List.map_cons,calendarCost,ih,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x) (cg.intervalIntegrable _ _)]

theorem calendar_cost_append (F : ℝ → ℝ) (t u b d : ℝ) (l : List ℝ) :
    calendarCost F t u b (l++[d])=calendarCost F t u b l+
      (b-2*l.length)*(F (min t d)-F (min t (lastDate u l))) := by
  induction l generalizing u b with
  | nil => simp [calendarCost,lastDate]
  | cons a l ih =>
    simp only [List.cons_append,calendarCost,ih,List.length_cons,Nat.cast_add,Nat.cast_one,lastDate,List.foldl_cons]
    ring

theorem rank_dates_entry {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    lastDate 0 ((List.ofFn (rankFinish w)).take i.val)=rankEntry w i := by
  by_cases first : i.val=0
  · rw [first,List.take_zero,rank_entry_zero w i first];rfl
  · let j : Fin n := ⟨i.val-1,by omega⟩
    have before : i.val-1<(List.ofFn (rankFinish w)).length := by simp;omega
    have next : i.val-1+1=i.val := by omega
    have sn := List.take_succ_eq_append_getElem before
    rw [next] at sn
    rw [sn,lastDate,List.foldl_append]
    simpa only [List.foldl_cons,List.foldl_nil,List.getElem_ofFn] using (rank_entry_predecessor w i first).symm

theorem cost_on_rank_calendar {n : ℕ} (F : ℝ → ℝ) (t : NNReal) (w : Fin n → ℝ) (h : ℕ) :
    calendarCost F t 0 ((endCount n:ℝ)-1) ((List.ofFn (rankFinish w)).take h)=
      -(∑ i ∈ univ.filter (fun i : Fin n => i.val<h),negBracketAtRank F i t w) := by
  induction h with
  | zero => simp [calendarCost]
  | succ h ih =>
    by_cases valid : h<n
    · let i : Fin n := ⟨h,valid⟩
      have ok : h<(List.ofFn (rankFinish w)).length := by simpa using valid
      have eq : univ.filter (fun j : Fin n => j.val<h+1)=insert i (univ.filter (fun j : Fin n => j.val<h)) := by
        ext j;simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
        change j.val<h+1 ↔ j.val=h ∨ j.val<h
        omega
      rw [List.take_succ_eq_append_getElem ok,calendar_cost_append,eq,sum_insert (by simp [i]),ih]
      have atStart : lastDate 0 ((List.ofFn (rankFinish w)).take h)=rankEntry w i := rank_dates_entry w i
      rw [atStart,List.length_take,List.length_ofFn,min_eq_left valid.le,List.getElem_ofFn]
      have price := original_pair_stage_rate i
      change ((otherPartners i:ℝ)+1)=(endCount n:ℝ)-1-2*(h:ℝ) at price
      rw [←price]
      simp only [negBracketAtRank,weightedAtRank,clippedEntry,clippedFinish,mul_zero,zero_sub]
      change _ = -(-(((otherPartners i:ℝ)+1)*(F (min (t:ℝ) (rankFinish w i))-F (min (t:ℝ) (rankEntry w i))))+_)
      ring
    · have bound : (List.ofFn (rankFinish w)).length≤h := by simp;omega
      have eq : univ.filter (fun i : Fin n => i.val<h+1)=univ.filter (fun i : Fin n => i.val<h) := by
        ext i;simp [show i.val<h by omega,show i.val<h+1 by omega]
      simpa only [List.take_of_length_le bound,List.take_of_length_le (bound.trans (Nat.le_succ _)),eq] using ih
end GTAll.Clocks
