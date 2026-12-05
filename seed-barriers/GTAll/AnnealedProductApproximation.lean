import GTAll.AnnealedBernoulliExpansion

namespace GTAll.ERCenter
open Finset Complex

/-- Telescoping comparison of characteristic factors with no growth in the
number of rows. Both the true and Gaussian characteristic factors have
norm at most one. -/
theorem complex_product_error {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (normA : ∀ i∈s,‖a i‖≤1) (normB : ∀ i∈s,‖b i‖≤1) :
    ‖(∏ i∈s,a i)-(∏ i∈s,b i)‖≤∑ i∈s,‖a i-b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have A := normA i (mem_insert_self _ _)
    have A' (j) (hj : j∈s) := normA j (mem_insert_of_mem hj)
    have B' (j) (hj : j∈s) := normB j (mem_insert_of_mem hj)
    have prodB : ‖∏ j∈s,b j‖≤1 := by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) B'
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    calc ‖a i*(∏ j∈s,a j)-b i*(∏ j∈s,b j)‖ =
            ‖(a i-b i)*(∏ j∈s,b j)+a i*((∏ j∈s,a j)-(∏ j∈s,b j))‖ := by congr 1; ring
         _ ≤ _ := norm_add_le _ _
         _ ≤ _ := by
           rw [norm_mul,norm_mul]
           exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) prodB)
             ((mul_le_of_le_one_left (norm_nonneg _) A).trans (ih A' B'))

/-- Gaussian replacement for a single centered Bernoulli factor on the
actual variance scale. The variance vanishes automatically at both endpoints
of the Bernoulli parameter. -/
theorem centered_bernoulli_gaussian_factor {p u : ℝ} (hp : 0≤p) (p1 : p≤1) (small : |u|≤1) :
    let v : ℝ := p*(1-p)*u^2
    ‖(1-(p:ℂ))*Complex.exp (((-p*u:ℝ):ℂ)*I)+(p:ℂ)*Complex.exp ((((1-p)*u:ℝ):ℂ)*I)-
      Complex.exp (-(v:ℂ)/2)‖≤2*p*(1-p)*|u|^3 := by
  let v : ℝ := p*(1-p)*u^2
  have q := sub_nonneg.mpr p1
  have pn : 0≤p*(1-p) := mul_nonneg hp q
  have lim : p*(1-p)≤1 := (mul_le_of_le_one_right hp (sub_le_self _ hp)).trans p1
  have vn : 0≤v := mul_nonneg pn (sq_nonneg _)
  have u2 : u^2≤1 := by nlinarith only [sq_abs u,mul_self_le_mul_self (abs_nonneg u) small]
  have v1 : v≤1 := (mul_le_of_le_one_right pn u2).trans lim
  have vd : ‖(-(v:ℂ)/2)‖=v/2 := by simp [norm_div,Real.norm_eq_abs,abs_of_nonneg vn]
  have corr := Complex.norm_exp_sub_one_sub_id_le (vd.le.trans (by linarith only [v1] : v/2≤1))
  have eq : ‖(1-(p:ℂ)*(1-(p:ℂ))*(u:ℂ)^2/2)-Complex.exp (-(v:ℂ)/2)‖=
      ‖Complex.exp (-(v:ℂ)/2)-1-(-(v:ℂ)/2)‖ := by
    rw [←norm_neg (Complex.exp _-1- _)]
    congr 1
    dsimp only [v]
    push_cast; ring
  have price : (v/2)^2≤p*(1-p)*|u|^3 := by
    have low := mul_le_mul_of_nonneg_right lim (abs_nonneg u)
    have s : p*(1-p)*|u|≤1 := low.trans (by simpa only [one_mul] using small)
    have t := mul_le_of_le_one_right (mul_nonneg pn (pow_nonneg (abs_nonneg u) 3)) s
    have id : v^2=(p*(1-p)*|u|^3)*(p*(1-p)*|u|) := by
      calc v^2 = (p*(1-p))^2 * (|u|^2)^2 := by dsimp only [v]; rw [sq_abs]; ring
           _ = _ := by ring
    nlinarith only [id,t,sq_nonneg v]
  dsimp only
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1-(p:ℂ)*(1-(p:ℂ))*(u:ℂ)^2/2) _).trans
  change _+‖(1-(p:ℂ)*(1-(p:ℂ))*(u:ℂ)^2/2)-Complex.exp (-(v:ℂ)/2)‖≤_
  rw [eq]
  rw [vd] at corr
  linarith only [centered_bernoulli_expansion hp p1 small,corr,price]

end GTAll.ERCenter
