import GTAll.AnnealedProductApproximation

namespace GTAll.ERCenter
open Finset Complex

private theorem imaginary_taylor {u : ℝ} (h : |u|≤1) :
    ‖Complex.exp ((u:ℂ)*I)-(1+(u:ℂ)*I-(u:ℂ)^2/2)‖≤|u|^3 := by
  let z : ℂ := (u:ℂ)*I
  have norm : ‖z‖=|u| := by simp [z]
  have exp := Complex.exp_bound (n:=3) (norm.le.trans h) (by decide)
  have eq : (∑ i∈range 3,z^i/i.factorial)=1+(u:ℂ)*I-(u:ℂ)^2/2 := by
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,
      Nat.cast_one,div_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [z]
    rw [mul_pow,Complex.I_sq]
    ring
  rw [eq,norm] at exp
  apply exp.trans
  apply mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
  norm_num [Nat.factorial]

/-- A physical row observed at several times can take more than two
values. Its centered characteristic factor admits the same small-jump
estimate for any finite categorical law, including zero-mass states. -/
theorem categorical_gaussian_factor {I : Type*} [Fintype I] (p x : I → ℝ)
    {m : ℝ} (mn : 0≤m) (small : m≤1) (pn : ∀ i,0≤p i) (prob : ∑ i,p i=1)
    (center : ∑ i,p i*x i=0) (size : ∀ i,|x i|≤m) :
    let v := ∑ i,p i*(x i)^2
    ‖(∑ i,(p i:ℂ)*Complex.exp ((x i:ℂ)*Complex.I)) - Complex.exp (-(v:ℂ)/2)‖≤2*m*v := by
  intro v
  let T (a : ℝ) : ℂ := 1+(a:ℂ)*Complex.I-(a:ℂ)^2/2
  have vn : 0≤v := sum_nonneg (fun i _ => mul_nonneg (pn i) (sq_nonneg _))
  have vs : v≤m^2 := by
    calc v ≤ ∑ i,p i*m^2 := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
           (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (size i) 2) (pn i))
         _ = _ := by rw [←sum_mul,prob,one_mul]
  have vm : v≤m := vs.trans (by nlinarith only [mul_nonneg mn (sub_nonneg.mpr small)])
  have P : ∑ i,(p i:ℂ)=1 := by exact_mod_cast prob
  have C : ∑ i,(p i:ℂ)*(x i:ℂ)=0 := by exact_mod_cast center
  have V : ∑ i,(p i:ℂ)*(x i:ℂ)^2=(v:ℂ) := by dsimp only [v]; push_cast; rfl
  have poly : ∑ i,(p i:ℂ)*T (x i)=1-(v:ℂ)/2 := by
    simp_rw [show ∀ i,(p i:ℂ)*T (x i)=(p i:ℂ)+((p i:ℂ)*(x i:ℂ))*Complex.I-(p i:ℂ)*(x i:ℂ)^2/2 by
      intro i; dsimp only [T]; ring]
    rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_div,P,C,V,zero_mul,add_zero]
  let R i := (p i:ℂ)*(Complex.exp ((x i:ℂ)*Complex.I)-T (x i))
  have tr : ‖∑ i,R i‖≤m*v := by
    apply (norm_sum_le ..).trans
    rw [show m*v=∑ i,m*(p i*(x i)^2) by dsimp only [v]; rw [mul_sum]]
    apply sum_le_sum
    intro i _
    dsimp only [R]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pn i)]
    have b := mul_le_mul_of_nonneg_left (imaginary_taylor ((size i).trans small)) (pn i)
    apply b.trans
    rw [pow_succ,sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left (size i) (mul_nonneg (pn i) (sq_nonneg (x i)))]
  have df : (∑ i,(p i:ℂ)*Complex.exp ((x i:ℂ)*Complex.I))-(1-(v:ℂ)/2)=∑ i,R i := by
    dsimp only [R]; simp_rw [mul_sub]; rw [sum_sub_distrib,poly]
  have vd : ‖(-(v:ℂ)/2)‖=v/2 := by simp [norm_div,Real.norm_eq_abs,abs_of_nonneg vn]
  have corr := Complex.norm_exp_sub_one_sub_id_le (vd.le.trans (by linarith only [vm,small] : v/2≤1))
  rw [vd] at corr
  have price : (v/2)^2≤m*v := by nlinarith only [mul_le_mul_of_nonneg_right vm vn,sq_nonneg v]
  have err : ‖(1-(v:ℂ)/2)-Complex.exp (-(v:ℂ)/2)‖≤m*v := by
    have id : (1-(v:ℂ)/2)-Complex.exp (-(v:ℂ)/2)= -(Complex.exp (-(v:ℂ)/2)-1-(-(v:ℂ)/2)) := by ring
    rw [id,norm_neg]; exact corr.trans price
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1-(v:ℂ)/2) _).trans
  rw [df]; linarith only [tr,err]
end GTAll.ERCenter
