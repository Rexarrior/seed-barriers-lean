import GTAll.DeadlineConditionalGaps

namespace GTAll.Clocks
open Finset MeasureTheory ProbabilityTheory Real
open Classical

private theorem inverse_queue_bounds {q ψ a m : ℝ} (mp : 0<m) (lower : m≤ψ) (err : |q-ψ|≤a) (slack : 2*a≤m) :
    0<q ∧ |q⁻¹-ψ⁻¹|≤2*a*(ψ⁻¹)^2 ∧ |q⁻¹|≤2/m ∧ (q⁻¹)^2≤4*(ψ⁻¹)^2 := by
  have pp := mp.trans_le lower
  have diff := abs_le.mp err
  have qp : 0<q := by linarith
  have half : ψ/2≤q := by linarith
  have iq : q⁻¹≤2/ψ := by
    rw [inv_eq_one_div,div_le_div_iff₀ qp pp]; linarith
  refine ⟨qp,?_,?_,?_⟩
  · have eq : q⁻¹-ψ⁻¹= -(q-ψ)*q⁻¹*ψ⁻¹ := by field_simp
    rw [eq,abs_mul,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr qp),abs_of_pos (inv_pos.mpr pp)]
    calc
      _ ≤ (a*(2/ψ))*ψ⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul err iq (inv_nonneg.mpr qp.le)
        ((abs_nonneg _).trans err)) (inv_nonneg.mpr pp.le)
      _ = _ := by ring
  · rw [abs_of_pos (inv_pos.mpr qp)]
    exact iq.trans (div_le_div_of_nonneg_left (by norm_num) mp lower)
  · exact (pow_le_pow_left₀ (inv_nonneg.mpr qp.le) iq 2).trans_eq (by ring)

/-- Quantitative nominal-to-actual clock correction at any subset of the
early ranks. The printed O(log n) displacement follows from the sum of
inverse *squares* and the absolute queue error. -/
theorem nominal_clock_correction {I : Type*} [Fintype I] (q ψ : I → ℝ) (hit : Finset I)
    {a m : ℝ} (mp : 0<m) (lower : ∀ i,m≤ψ i) (err : ∀ i,|q i-ψ i|≤a) (slack : 2*a≤m) :
    |(∑ i∈hit,(q i)⁻¹)-(∑ i∈hit,(ψ i)⁻¹)|≤2*a*(∑ i∈hit,((ψ i)⁻¹)^2) ∧
    (∀ i,|(q i)⁻¹|≤2/m) ∧ (∑ i∈hit,((q i)⁻¹)^2)≤4*(∑ i∈hit,((ψ i)⁻¹)^2) := by
  have each (i) := inverse_queue_bounds mp (lower i) (err i) slack
  refine ⟨?_,fun i => (each i).2.2.1,?_⟩
  · rw [←sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => (each i).2.1))
  · rw [mul_sum]; exact sum_le_sum (fun i _ => (each i).2.2.2)

/-- Conditional endpoint bound expressed via the *nominal* input. The
left side is the elapsed time computed from the original coordinates
of the prescribed calendar branch. -/
theorem conditional_nominal_endpoint {n h : ℕ} (s : CalendarBranch n h)
    (hit : Finset (Fin h)) (ψ : Fin h → ℝ) {a m U e : ℝ}
    (mp : 0<m) (vp : 0<U) (ep : 0<e) (lower : ∀ i,m≤ψ i)
    (err : ∀ i,|(s.queues i:ℝ)-ψ i|≤a) (slack : 2*a≤m)
    (budget : (∑ i∈hit,((ψ i)⁻¹)^2)≤U) (an : 0≤a) :
    let elapsed (x : Fin n → ℝ) := ∑ i∈hit,s.standardGaps x i/(s.queues i:ℝ)
    (cond (clockProduct n) s.occurs).real {x | e+2*a*U≤|elapsed x-(∑ i∈hit,(ψ i)⁻¹)|}≤
      2*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m)))) := by
  let q (i : Fin h) : ℝ := s.queues i
  let w (i : Fin h) := if i∈hit then (q i)⁻¹ else 0
  have adjust := nominal_clock_correction q ψ hit mp lower err slack
  have maxw (i) : |w i|≤2/m := by
    by_cases mem : i∈hit
    · simpa [w,mem] using adjust.2.1 i
    · simp [w,mem]; positivity
  have square : (∑ i,(w i)^2)≤4*U := by
    have id : (∑ i,(w i)^2)=∑ i∈hit,((q i)⁻¹)^2 := by
      simp only [w,ite_pow,zero_pow (by decide : 2≠0),←sum_filter]; simp
    rw [id]; exact adjust.2.2.trans (by gcongr)
  have prob := calendar_endpoint_fluctuation s w (by positivity : 0<2/m) (by positivity : 0<4*U) ep maxw square
  apply (measureReal_mono (μ:=cond (clockProduct n) s.occurs) _).trans prob
  intro x hx
  change e+2*a*U≤|(∑ i∈hit,s.standardGaps x i/(q i))-(∑ i∈hit,(ψ i)⁻¹)| at hx
  change e≤|∑ i,w i*(s.standardGaps x i-1)|
  have id : (∑ i,w i*(s.standardGaps x i-1))=(∑ i∈hit,s.standardGaps x i/q i)-(∑ i∈hit,(q i)⁻¹) := by
    simp only [w,ite_mul,zero_mul,←sum_filter,←sum_sub_distrib]
    simp only [filter_mem_eq_inter,univ_inter]; apply sum_congr rfl; intro i _; ring
  rw [id]
  have shift := adjust.1.trans (mul_le_mul_of_nonneg_left budget (by positivity))
  linarith only [hx,shift,abs_sub_le (∑ i∈hit,s.standardGaps x i/q i) (∑ i∈hit,(q i)⁻¹) (∑ i∈hit,(ψ i)⁻¹)]

end GTAll.Clocks
