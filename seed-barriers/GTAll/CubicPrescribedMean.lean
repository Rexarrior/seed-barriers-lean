import GTAll.CubicERFamily
import GTAll.ClockDriftTests

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ClockMargins GTAll.Clocks GTAll.TypedMargin GTAll.Prescribed GTAll.ERCenter GTAll.Rows Finset MeasureTheory
set_option autoImplicit false

theorem prescribed_one_mass {n : ℕ} [Nonempty (Fin n)] (deg : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {d : ℝ} (large : 4≤d) (avg : mean (fun i => (deg i:ℝ))=d) (lower : ∀ i,d/2≤deg i)
    (band : 0≤cubicB (GTAll.Prescribed.response deg d (thresholdCDF ν)) d) : ν.real {1}≤4/d := by
  have dp : 0<d := by linarith
  have ws := weight_sum dp avg
  have bnd (i : Fin n) : d/4≤((deg i-1).descFactorial 1:ℝ) := by
    have h : 1≤deg i := by exact_mod_cast (show (1:ℝ)≤deg i by linarith only [lower i,large])
    simp only [Nat.descFactorial_one,Nat.cast_sub h,Nat.cast_one]
    linarith only [lower i,large]
  have moment_low : d/4≤moment deg d 1 := by
    calc _ = ∑ i,weight deg d i*(d/4) := by rw [←sum_mul,ws,one_mul]
         _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bnd i) (by dsimp [weight]; positivity))
  have deriv := response_at_zero deg d (thresholdCDF ν) 1
  simp only [iteratedDeriv_one,Function.iterate_one,cdf_step,Nat.zero_add] at deriv
  dsimp [cubicB] at band
  rw [deriv] at band
  have m := (mul_nonneg_iff_of_pos_left dp).mp band
  apply (le_div_iff₀ dp).mpr
  nlinarith only [m,mul_le_mul_of_nonneg_right moment_low (measureReal_nonneg : 0≤ν.real {1})]

/-- Identity between the original mean of the stopped queue and the same
    size-biased excess response whose derivatives enter the cubic assumptions. -/
theorem cubic_prescribed_drift {n k : ℕ} [Nonempty (Fin n)] (deg : Fin n → ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {d : ℝ} (dp : 0<d) (avg : mean (fun i => (deg i:ℝ))=d)
    (size : (endCount k:ℝ)=n*d) (a : ℕ) {t : ℝ} (tp : 0≤t) :
    testDrift (k:=k) deg (fun _ => ν) a t=n*d*(1-hitProb t)*
      drift (GTAll.Prescribed.response deg d (thresholdCDF ν)) ((a:ℝ)/n) (hitProb t) := by
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  have total : (∑ i,(deg i:ℝ))=n*d := by
    unfold mean at avg; rw [Fintype.card_fin] at avg
    calc _ = (n:ℝ)*((n:ℝ)⁻¹*(∑ i,(deg i:ℝ))) := by field_simp
         _ = n*d := by rw [avg]
  have eq := centered_drift deg (fun _ => ν) a tp (total ▸ mul_pos np dp)
  simp only [Fintype.card_fin,total] at eq
  have same := typed_physical_response deg avg (fun _ => thresholdCDF ν) (hitProb t)
  unfold testDrift; rw [size]
  convert eq using 1
  rw [←same]
  rfl
end GTAll.CubicPassage
