import GTAll.ObservedHistoryCap
import GTAll.WaitingCap

namespace GTAll.Enumeration
open MeasureTheory Finset GTAll.Clocks
set_option autoImplicit false

/-- Number of consecutive physical service gaps whose arrival is before the
    observation time. Each step uses the remaining time after previous waits. -/
noncomputable def served (gap : ℕ → ℝ) : ℕ → ℕ → ℝ → ℕ
  | 0,_,_ => 0
  | k+1,j,h => if gap j≤h then 1+served gap k (j+1) (h-gap j) else 0

theorem service_prefix (gap : ℕ → ℝ) {m : ℕ} (mp : 0<m) (k j : ℕ) (h : ℝ)
    (reach : m≤served gap k j h) : ∑ i : Fin m,gap (j+i.val)≤h := by
  induction m generalizing k j h with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [served] at reach
    | succ k =>
      by_cases first : gap j≤h
      · rw [served,if_pos first] at reach
        rw [Fin.sum_univ_succ]
        cases m with
        | zero => simpa using first
        | succ m =>
          have bound := ih (by omega) k (j+1) (h-gap j) (by omega)
          simp only [Fin.val_zero,add_zero,Fin.val_succ]
          simp_rw [show ∀ i : Fin (m+1),j+(i.val+1)=(j+1)+i.val by intro i; omega]
          linarith
      · simp [served,first] at reach

/-- Waiting innovations have their original independent exponential law even
    when observed jointly with arbitrary independent seeds and threshold data.
    Only the first m innovations enter the overflow bound. -/
theorem serviced_overflow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m M k : ℕ) (mp : 0<m) (room : 2*m≤M) (h : ℝ) (cap : 4*M*h≤(m:ℝ))
    (first : Ω → Fin m → ℝ) (law : MeasurePreserving first μ (Measure.pi (fun _ : Fin m => lifetime)))
    (gaps : Ω → ℕ → ℝ) (physical : ∀ w i,gaps w i.val=first w i/((M:ℝ)-1-2*(i.val:ℝ))) :
    μ.real {w | m<served (gaps w) k 0 h}≤Real.exp (-(2*(Real.exp (-(1/2:ℝ))-1/2)^2)*m) := by
  let S := {x : Fin m → ℝ | (∑ i,x i/((M:ℝ)-1-2*(i.val:ℝ)))≤h}
  have pre : {w | m<served (gaps w) k 0 h}⊆first ⁻¹' S := by
    intro w hw
    have bound := service_prefix (gaps w) mp k 0 h (Nat.le_of_lt hw)
    simp only [zero_add] at bound
    simpa only [S,Set.mem_preimage,Set.mem_setOf_eq,←physical] using bound
  apply (measureReal_mono pre).trans
  apply le_trans _ (waiting_overflow m M mp room h cap)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (Measure.le_map_apply law.aemeasurable S).trans_eq (congrArg (fun m => m S) law.map_eq)
end GTAll.Enumeration
