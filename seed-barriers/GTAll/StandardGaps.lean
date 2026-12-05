import GTAll.TraceDecode
import GTAll.ClockSurvival

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

/-- Multiplying a physical exponential gap by its own hazard gives a unit exponential. -/
theorem standard_gap (m : ℕ) : MeasurePreserving (fun t : ℝ => ((m:ℝ)+1)*t) (gapLaw m) lifetime := by
  let r := (m:ℝ)+1
  have pos : 0<r := by dsimp [r]; positivity
  have meas : Measurable (fun t : ℝ => r*t) := measurable_const.mul measurable_id
  refine ⟨meas,Measure.ext_of_Iic _ _ (fun t => ?_)⟩
  change (Measure.map (fun t : ℝ => r*t) (gapLaw m)) (Iic t)=lifetime (Iic t)
  rw [Measure.map_apply meas measurableSet_Iic]
  have pre : (fun x : ℝ => r*x) ⁻¹' Iic t=Iic (t/r) := by
    ext x; change r*x≤t ↔ x≤t/r; rw [le_div_iff₀ pos,mul_comm]
  rw [pre,←ofReal_measureReal (μ:=gapLaw m),←ofReal_measureReal (μ:=lifetime),←cdf_eq_real,←cdf_eq_real]
  change ENNReal.ofReal (exponentialCDFReal r (t/r))=ENNReal.ofReal (exponentialCDFReal 1 t)
  simp only [exponentialCDFReal_eq pos,exponentialCDFReal_eq zero_lt_one,le_div_iff₀ pos,zero_mul,one_mul,mul_div_cancel₀ t pos.ne']

noncomputable def standardized : (k : ℕ) → WaitTape k → Fin k → ℝ
  | 0,_ => fun i => Fin.elim0 i
  | k+1,w => Fin.cons (((endCount k:ℝ)+1)*w.1) (standardized k w.2)

theorem standardized_law (k : ℕ) : MeasurePreserving (standardized k) (waitingLaw k)
    (Measure.pi (fun _ : Fin k => lifetime)) := by
  induction k with
  | zero =>
    have meas : Measurable (standardized 0) := measurable_of_subsingleton_codomain _
    refine ⟨meas,?_⟩
    change (Measure.dirac ()).map (standardized 0)=_
    rw [Measure.map_dirac meas,Measure.pi_of_empty _ (standardized 0 ())]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (0 : Fin (k+1))
    have law := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => lifetime) (0 : Fin (k+1))).symm e
    have joint := law.comp ((standard_gap (endCount k)).prod ih)
    apply (show standardized (k+1)=e.symm ∘ Prod.map (fun t : ℝ => ((endCount k:ℝ)+1)*t) (standardized k) from ?_) ▸ joint
    funext g i
    rcases g with ⟨a,b⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [standardized,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv,Fin.insertNth_zero',Function.comp_def,Prod.map]

/-- Each position of the physical tape has exactly its manuscript hazard M-1-2j. -/
theorem gap_at (k : ℕ) (g : WaitTape k) (i : Fin k) :
    (waitList k g)[i.val]?=some (standardized k g i/((endCount k:ℝ)-1-2*(i.val:ℝ))) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.cast_zero,waitList,List.getElem?_cons_zero,standardized,Fin.cons_zero]
      change some g.1=some ((((endCount k:ℝ)+1)*g.1)/((endCount (k+1):ℝ)-1-2*0))
      congr 1
      rw [endCount,Nat.cast_add,Nat.cast_ofNat]
      have pos : 0<(endCount k:ℝ)+1 := by positivity
      rw [show (endCount k:ℝ)+2-1-2*0=(endCount k:ℝ)+1 by ring, mul_comm, mul_div_cancel_right₀ _ pos.ne']
    · simpa [standardized,waitList,endCount,Nat.cast_add,show ∀ n : ℝ,n+2-1-2*((j.val:ℝ)+1)=n-1-2*(j.val:ℝ) by intro n; ring] using ih g.2 j
end GTAll.Clocks
