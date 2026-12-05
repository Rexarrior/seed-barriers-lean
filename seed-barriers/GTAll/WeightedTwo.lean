import GTAll.TypedJets
import GTAll.MiddleMargin

namespace GTAll.TypedMargin
open Finset Set GTAll.Rows GTAll.Prescribed
set_option autoImplicit false
variable {V : Type*} [Fintype V] [Nonempty V]

theorem weight_error (degree : V → ℕ) {d h : ℝ} (dp : 0<d)
    (envelope : ∀ i,|(degree i:ℝ)-d|≤h) (q : V → ℝ) (q0 : ∀ i,0≤q i) (q1 : ∀ i,q i≤1) :
    |(∑ i,weight degree d i*q i)-mean q|≤h/d := by
  let N := (Fintype.card V:ℝ)
  have np : 0<N := by dsimp [N]; positivity
  have point (i : V) : |weight degree d i*q i-N⁻¹*q i|≤N⁻¹*(h/d) := by
    have eq : weight degree d i*q i-N⁻¹*q i=N⁻¹*(((degree i:ℝ)-d)/d)*q i := by
      dsimp [weight,N]; field_simp; ring
    rw [eq,abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr np.le),abs_div,abs_of_pos dp,abs_of_nonneg (q0 i)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (envelope i) dp.le)
      (inv_nonneg.mpr np.le)) (q1 i) (q0 i) (by
        have hp := (abs_nonneg _).trans (envelope i)
        positivity)).trans_eq; ring
  unfold mean; rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => point i)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]; change N*(N⁻¹*(h/d))=h/d; field_simp; ring

theorem block_response {g : ℕ → ℝ} (non : ∀ j,0≤g j) {q : ℝ} (qp : 0≤q) (high : ∀ j≥2,q≤g j)
    {z : ℝ} (zp : 0≤z) (z1 : z≤1) {t : ℕ} (two : 2≤t) {x : ℝ} (xp : 0≤x) (mean : x≤t*z) :
    q*(x/(3+x))^2≤bin z t g := by
  let a := t/2
  have cut : 2*a≤t := by dsimp [a]; omega
  have enough : (t:ℝ)≤3*a := by exact_mod_cast (show t≤3*a by dsimp [a]; omega)
  have al : 0≤(a:ℝ)*z := mul_nonneg (Nat.cast_nonneg _) zp
  have b := mean.trans (mul_le_mul_of_nonneg_right enough zp)
  have rat : x/(3+x)≤a*z/(1+a*z) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [b])
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg xp (by linarith)) rat 2) qp).trans
    (two_hit_lower zp z1 qp cut non high)

theorem weighted_two (degree : V → ℕ) {d : ℝ} (dp : 0<d) (g : V → ℕ → ℝ) (q : V → ℝ)
    (gp : ∀ i j,0≤g i j) (qp : ∀ i,0≤q i) (high : ∀ i j,j≥2 → q i≤g i j) {z x : ℝ}
    (zp : z∈Set.Icc 0 1) (xp : 0≤x) (two : ∀ i,2≤degree i-1) (trials : ∀ i,x≤(degree i-1:ℕ)*z) :
    (∑ i,weight degree d i*q i)*(x/(3+x))^2≤typedResponse degree d g z := by
  rw [sum_mul]; apply sum_le_sum; intro i _
  rw [mul_assoc]; apply mul_le_mul_of_nonneg_left (block_response (gp i) (qp i) (high i) zp.1 zp.2 (two i) xp (trials i))
  unfold weight; positivity

end GTAll.TypedMargin
