import GTAll.ClockSurvival
import GTAll.PhysicalCap
import GTAll.EndpointCounts

namespace GTAll.Clocks
open Finset MeasureTheory GTAll.Endpoints
set_option autoImplicit false

/-- A uniform overflow bound on the independent waiting innovations. The
    argument counts innovations longer than 1/2 and uses their exact tail. -/
theorem waiting_supply (m : ℕ) (mp : 0<m) :
    let c := 2*(Real.exp (-(1/2:ℝ))-1/2)^2
    0<c ∧ (Measure.pi (fun _ : Fin m => lifetime)).real {w | ∑ i,w i≤(m:ℝ)/4}≤Real.exp (-c*m) := by
  haveI : Nonempty (Fin m) := ⟨⟨0,mp⟩⟩
  have n : 0<(m:ℝ) := by exact_mod_cast mp
  let p := Real.exp (-(1/2:ℝ))
  have gap : 0<p-1/2 := by dsimp [p]; linarith only [Real.add_one_lt_exp (show -(1/2:ℝ)≠0 by norm_num)]
  let f := fun (_ : Fin m) (t : ℝ) => decide ((1/2:ℝ)<t)
  have meas (i) : Measurable (f i) := by
    apply measurable_to_bool; change MeasurableSet {x : ℝ | decide ((1/2:ℝ)<x)=true}
    simp only [decide_eq_true_eq]; exact measurableSet_Ioi
  have prob : lifetime.real {x | (1/2:ℝ)<x}=p := survival (by norm_num)
  have exp : expectedCount (fun _ : Fin m => lifetime) f=(m:ℝ)*p := by
    simp only [expectedCount,f,decide_eq_true_eq,prob,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  let err := (p-1/2)*m
  have ep : 0<err := mul_pos gap n
  have bound := endpoint_upper (fun _ : Fin m => lifetime) (fun i x => !(f i x))
    (fun i => (measurable_of_finite (fun b : Bool => !b)).comp (meas i)) ep
  simp_rw [count_complements _ f meas,exp] at bound
  rw [Fintype.card_fin] at bound
  dsimp only
  refine ⟨by positivity,?_⟩
  apply le_trans _ (bound.trans_eq ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [clocks_positive m] with w pos small
    have count : (1/2:ℝ)*countTrue f w≤∑ i,w i := by
      rw [countTrue,mul_sum]
      apply sum_le_sum; intro i _
      simp only [f,decide_eq_true_eq]
      by_cases h : (1/2:ℝ)<w i
      · simpa only [if_pos h,mul_one] using h.le
      · simpa only [if_neg h,mul_zero] using (pos i).le
    change (∑ i,w i)≤(m:ℝ)/4 at small
    change (p-1/2)*(m:ℝ)≤(m:ℝ)*p-countTrue f w
    nlinarith only [count,small]
  · congr 1; dsimp [err,p]; field_simp; ring

/-- Comparing actual harmonic waiting denominators with the full initial
    rate makes the time error a function of the capped independent data. -/
theorem waiting_overflow (m M : ℕ) (mp : 0<m) (room : 2*m≤M) (h : ℝ) (cap : 4*M*h≤(m:ℝ)) :
    let c := 2*(Real.exp (-(1/2:ℝ))-1/2)^2
    (Measure.pi (fun _ : Fin m => lifetime)).real
      {w | ∑ i : Fin m,w i/((M:ℝ)-1-2*(i.val:ℝ))≤h}≤Real.exp (-c*m) := by
  apply le_trans _ (waiting_supply m mp).2
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_positive m] with w pos small
  have M0 : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have times : ∑ i : Fin m,w i/M≤∑ i : Fin m,w i/((M:ℝ)-1-2*(i.val:ℝ)) := by
    apply sum_le_sum
    intro i _
    have i1 : 2*i.val+2≤M := by omega
    have i1' : 2*(i.val:ℝ)+2≤M := by exact_mod_cast i1
    exact div_le_div_of_nonneg_left (pos i).le (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) i.val])
  have t := times.trans small
  rw [←sum_div] at t
  have l := (div_le_iff₀ M0).mp t
  change (∑ i,w i)≤(m:ℝ)/4
  nlinarith only [cap,l]
end GTAll.Clocks
