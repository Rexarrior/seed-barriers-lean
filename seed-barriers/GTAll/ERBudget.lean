import GTAll.ERMaximal
import GTAll.ClockMoments
import GTAll.PrescribedRows

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open MeasureTheory Finset GTAll.Prescribed GTAll.Marks GTAll.Rows GTAll.Clocks GTAll.ERCenter

private theorem bin_linear (p A B : ℝ) (t : ℕ) (f g : ℕ → ℝ) :
    bin p t (fun k => A*f k+B*g k)=A*bin p t f+B*bin p t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [bin,ih,ih (fun k => f (k+1)) (fun k => g (k+1))]; ring

theorem parameter_envelope (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (zero : thresholdCDF ν 0=0) :
    let p := μ.real {true}
    erParameter ν μ t≤thresholdCDF ν 1*(t*p)+(t*p)^2/2 := by
  let p := μ.real {true}
  let g := thresholdCDF ν
  have q0 : 0≤g 1 := measureReal_nonneg
  have bound (j : ℕ) : g j≤g 1*(j:ℝ)+(1/2:ℝ)*((j:ℝ)*(j-1)) := by
    obtain rfl|nz := eq_or_ne j 0
    · simp [g,zero]
    obtain rfl|no := eq_or_ne j 1
    · simp
    have big : (2:ℝ)≤j := by exact_mod_cast (show 2≤j by omega)
    have top : g j≤1 := (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
    nlinarith [mul_nonneg q0 (Nat.cast_nonneg (α:=ℝ) j),mul_nonneg (sub_nonneg.mpr big) (show 0≤(j:ℝ)+1 by positivity)]
  have pp : p≤1 := (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have h := bin_mono_payoff (show 0≤p from measureReal_nonneg) pp t bound
  have id : erParameter ν μ t=bin p t g := by
    rw [←threshold_crossing_real]; exact congrArg ENNReal.toReal (threshold_binomial_parameter t ν μ).symm
  dsimp only
  rw [id]
  apply h.trans
  rw [bin_linear p (g 1) (1/2) t (fun j => (j:ℝ)) (fun j => (j:ℝ)*(j-1))]
  obtain ⟨first,second⟩ := factorial_payoffs p t 0
  simp only [zero_add,zero_mul,mul_zero] at first second
  rw [first,second]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg p)]

/-- Exact sum of the two geometric budgets through every finite number
    of middle scales, with an upper constant independent of that number. -/
theorem dyadic_budget {n d L : ℝ} (hn : 0<n) (hd : 0<d) (hl : 0<L) (J : ℕ) :
    let step := fun j : ℕ => L/d^3*2^j
    (∑ j∈range J,(1/(n*d^4*(step j)^3)+1/(n*d^2*(step j)^2)))≤
      (8/7)*d^5/(n*L^3)+(4/3)*d^4/(n*L^2) := by
  let a := d^5/(n*L^3)
  let b := d^4/(n*L^2)
  have a0 : 0≤a := by dsimp [a]; positivity
  have b0 : 0≤b := by dsimp [b]; positivity
  have cube (j : ℕ) : ((2:ℝ)^j)^3=8^j := by rw [←pow_mul,Nat.mul_comm j,pow_mul]; norm_num
  have square (j : ℕ) : ((2:ℝ)^j)^2=4^j := by rw [←pow_mul,Nat.mul_comm j,pow_mul]; norm_num
  have eq (j : ℕ) : 1/(n*d^4*(L/d^3*2^j)^3)+1/(n*d^2*(L/d^3*2^j)^2)=
      a*(1/8)^j+b*(1/4)^j := by
    dsimp [a,b]; simp only [mul_pow,div_pow,one_pow,cube,square]; field_simp; ring
  have geom (r : ℝ) (p : 0≤r) (lt : r<1) : (∑ j∈range J,r^j)≤(1-r)⁻¹ :=
    sum_le_hasSum (range J) (fun j _ => pow_nonneg p j) (hasSum_geometric_of_lt_one p lt)
  change (∑ j∈range J,(1/(n*d^4*(L/d^3*2^j)^3)+1/(n*d^2*(L/d^3*2^j)^2)))≤_
  rw [Finset.sum_congr rfl (fun j (_ : j∈range J) => eq j),sum_add_distrib,←mul_sum,←mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (geom (1/8) (by norm_num) (by norm_num)) a0
  have h₂ := mul_le_mul_of_nonneg_left (geom (1/4) (by norm_num) (by norm_num)) b0
  norm_num at h₁ h₂
  have comb := add_le_add h₁ h₂
  apply comb.trans_eq
  dsimp [a,b]; ring

end GTAll.HitTimes
