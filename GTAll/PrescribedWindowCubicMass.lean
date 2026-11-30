import GTAll.DegreeExpansion

namespace GTAll.Prescribed
open Finset Filter Real GTAll.Endpoints

/-- The cubic degree moment in the variance of the leading Gaussian
field, with the linear Taylor term canceled by the exact list mean. -/
theorem gaussian_raw_cubic_mass (c C : ℝ) (cp : 0<c) :
    ∀ᶠ d : ℝ in atTop,∀ (n : ℕ),0<n → ∀ degree : Fin n → ℕ,
    mean (fun i => (degree i:ℝ))=d → (∀ i,|(degree i:ℝ)-d|≤C*sqrt d) →
    let q₁ := (1-c/d)/d
    |q₁/(n*d^2)*(∑ i,(degree i:ℝ)^3)-1|≤(4*C^2+c)/d := by
  filter_upwards [degree_band C,eventually_ge_atTop c] with d band dc
  intro n nz degree avg env q₁
  have dp := cp.trans_le dc
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  let y (i : Fin n) := (degree i:ℝ)-d
  have total : (∑ i,(degree i:ℝ))=n*d := by
    simp only [mean,Fintype.card_fin] at avg
    field_simp at avg; linarith only [avg]
  have sumzero : ∑ i,y i=0 := by dsimp [y]; rw [sum_sub_distrib,total]; simp
  let E (i : Fin n) := (degree i:ℝ)^3-d^3-3*d^2*y i
  have point (i : Fin n) : |E i|≤4*C^2*d^2 := by
    have degreeBounds := band.2 _ (env i)
    have ysmall : |y i|≤d := by dsimp only [y]; rw [abs_le]; constructor <;> linarith only [degreeBounds.1,degreeBounds.2,dp]
    have sq := pow_le_pow_left₀ (abs_nonneg _) (env i) 2
    rw [sq_abs,mul_pow,sq_sqrt dp.le] at sq
    have id : E i=(y i)^2*(3*d+y i) := by dsimp [E,y]; ring
    rw [id,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have fac : |3*d+y i|≤4*d := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity : 0≤3*d)]; linarith)
    exact (mul_le_mul sq fac (abs_nonneg _) (mul_nonneg (sq_nonneg C) dp.le)).trans_eq (by ring)
  have absSum := (Finset.abs_sum_le_sum_abs E univ).trans (sum_le_sum fun i _ => point i)
  have ratio : |(∑ i,(degree i:ℝ)^3)-n*d^3|≤n*(4*C^2*d^2) := by
    convert absSum using 1 <;> simp only [E,sum_sub_distrib,←mul_sum,sumzero,mul_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  let m := (∑ i,(degree i:ℝ)^3)/(n*d^3)
  have r : |m-1|≤4*C^2/d := by
    rw [show m-1=((∑ i,(degree i:ℝ)^3)-n*d^3)/(n*d^3) by dsimp only [m]; field_simp,abs_div,abs_of_pos (by positivity : 0<(n:ℝ)*d^3)]
    exact (div_le_div_of_nonneg_right ratio (by positivity)).trans_eq (by field_simp; ring)
  have a : 0≤1-c/d := sub_nonneg.mpr ((div_le_one dp).mpr dc)
  have b : 1-c/d≤1 := sub_le_self _ (div_nonneg cp.le dp.le)
  have id : q₁/(n*d^2)*(∑ i,(degree i:ℝ)^3)-1=(1-c/d)*(m-1)-c/d := by dsimp [q₁,m]; field_simp; ring
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg a,abs_of_nonneg (div_nonneg cp.le dp.le)]
  exact (add_le_add_right ((mul_le_of_le_one_left (abs_nonneg _) b).trans r) _).trans_eq (by ring)

end GTAll.Prescribed
