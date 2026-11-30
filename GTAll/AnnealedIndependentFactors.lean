import GTAll.AnnealedProductApproximation

namespace GTAll.ERCenter
open Finset Complex

/-- The total characteristic-function error for independent nonidentically
weighted centered Bernoulli factors. The price is twice the largest
normalized weight times the exact total variance, as in the reference
Gaussian calculation at the random minimizing rank. -/
theorem gaussian_product_error {ι : Type*} [Fintype ι] (p u : ι → ℝ) {m : ℝ}
    (hp : ∀ i,0≤p i) (p1 : ∀ i,p i≤1) (small : ∀ i,|u i|≤m) (m1 : m≤1) :
    let v (i : ι) : ℝ := p i*(1-p i)*(u i)^2
    let a (i : ι) := (1-(p i:ℂ))*Complex.exp (((-p i*u i:ℝ):ℂ)*I)+
      (p i:ℂ)*Complex.exp ((((1-p i)*u i:ℝ):ℂ)*I)
    ‖(∏ i,a i)-Complex.exp (-((∑ i,v i):ℂ)/2)‖≤2*m*∑ i,v i := by
  let v (i : ι) : ℝ := p i*(1-p i)*(u i)^2
  let a (i : ι) := (1-(p i:ℂ))*Complex.exp (((-p i*u i:ℝ):ℂ)*I)+
    (p i:ℂ)*Complex.exp ((((1-p i)*u i:ℝ):ℂ)*I)
  let b (i : ι) := Complex.exp (-(v i:ℂ)/2)
  have q (i : ι) := sub_nonneg.mpr (p1 i)
  have vn (i : ι) : 0≤v i := mul_nonneg (mul_nonneg (hp i) (q i)) (sq_nonneg _)
  have na (i : ι) : ‖a i‖≤1 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I,
      mul_one,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp i),abs_of_nonneg (q i)]
    linarith
  have nb (i : ι) : ‖b i‖≤1 := by
    have eq : b i=(Real.exp (-(v i)/2):ℂ) := by simp [b,Complex.ofReal_exp]
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith only [vn i])
  have one (i : ι) : ‖a i-b i‖≤2*m*v i := by
    have bound := centered_bernoulli_gaussian_factor (hp i) (p1 i) ((small i).trans m1)
    apply bound.trans
    calc 2*p i*(1-p i)*|u i|^3 = (2*v i)*|u i| := by dsimp only [v]; rw [pow_succ,sq_abs]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left (small i) (mul_nonneg (by norm_num) (vn i))).trans_eq (by ring)
  have prodB : (∏ i,b i)=Complex.exp (-((∑ i,v i):ℂ)/2) := by
    rw [←Complex.exp_sum]
    congr 1
    rw [←sum_div,sum_neg_distrib]
  dsimp only
  change ‖(∏ i,a i)-Complex.exp (-((∑ i,v i):ℂ)/2)‖≤_
  rw [←prodB,mul_sum]
  exact (complex_product_error univ a b (fun i _ => na i) (fun i _ => nb i)).trans
    (sum_le_sum (fun i _ => one i))

end GTAll.ERCenter
