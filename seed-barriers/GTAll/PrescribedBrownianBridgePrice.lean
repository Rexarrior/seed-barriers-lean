import GTAll.PrescribedGaussianBridgeScales
import GTAll.PrescribedBrownianUnits
import GTAll.PrescribedWindowPaperSeed
namespace GTAll.Prescribed
open Real Finset

/-- Under the degree envelope and the Brownian sparsity assumption the
number of occupied degree classes is at most a constant times a₀. -/
theorem brownian_occupied_classes {n : ℕ} (j : Fin n → ℕ) {d C K : ℝ}
    (d1 : 1≤d) (np : 0<(n:ℝ)) (kp : 0<K) (ku : K≤4*d^2) (sparse : 4*d^4≤n)
    (env : ∀ i,|(j i:ℝ)-d|≤C*sqrt d) :
    ((univ.image j).card:ℝ)≤(2*|C|+1)*brownianSeedUnit n K := by
  let a := brownianSeedUnit n K
  have ap := (brownian_units np kp).1
  have dp := zero_lt_one.trans_le d1
  have cube : a^3=(n:ℝ)/K := rpow_inv_natCast_pow (div_nonneg np.le kp.le) (by decide : 3≠0)
  have ds : sqrt d≤d := (sqrt_le_iff).mpr ⟨dp.le,by nlinarith only [mul_le_mul_of_nonneg_right d1 dp.le]⟩
  have small : (sqrt d)^3≤a^3 := by
    rw [cube,pow_succ,Real.sq_sqrt dp.le]
    apply (le_div_iff₀ kp).mpr
    calc d*sqrt d*K ≤ (d*d)*(4*d^2) := by gcongr
         _ = 4*d^4 := by ring
         _ ≤ _ := sparse
  have sa : sqrt d≤a := by
    by_contra! short
    exact (not_lt_of_ge small) (pow_lt_pow_left₀ short ap.le (by decide : 3≠0))
  have one : 1≤a := (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt d1 : 1≤sqrt d).trans sa
  have card := GTAll.Clocks.occupied_degree_count j (mul_nonneg (abs_nonneg C) (sqrt_nonneg d))
    (fun i => (env i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg d)))
  change _≤(2*|C|+1)*a
  nlinarith only [card,one,mul_le_mul_of_nonneg_left sa (abs_nonneg C)]

/-- Exact substitution in all four physical dyadic costs. Retaining the
seed sampling term also gives the paper's bound since R≥1. -/
theorem brownian_dyadic_price {n d K R r m D X lo : ℝ} (np : 0<n) (d1 : 1≤d)
    (kp : 0<K) (lp : 0<lo) (coef : lo*d^2≤K) (R1 : 1≤R) (_rn : 0≤r) (mn : 0≤m)
    (Dn : 0≤D) (Xn : 0≤X) (count : r≤D*brownianSeedUnit n K)
    (seeds : m≤X*brownianSeedUnit n K) :
    let a := brownianSeedUnit n K
    let h := R*brownianClockUnit n K
    (1+d⁻¹)/(n*K^2*h^3)+d^2/(n*K^2*h^2)+r*m/(n^2*K^2*h^4)+1/(n^2*d^2*K^2*h^4)≤
      (2+D*X)/R^3+(1/lo)/(a*R^2)+1/((d*a)^2*R^4) := by
  intro a h
  have dp := zero_lt_one.trans_le d1
  have rp := zero_lt_one.trans_le R1
  obtain ⟨ap,_,_,_,_,prod,_⟩ := brownian_units np kp
  have cube : a^3=n/K := rpow_inv_natCast_pow (div_nonneg np.le kp.le) (by decide : 3≠0)
  have ne := ((eq_div_iff kp.ne').mp cube).symm
  have ue : brownianClockUnit n K=1/(a*K) := by
    apply (eq_div_iff (mul_pos ap kp).ne').mpr
    change a*brownianClockUnit n K=1/K at prod
    calc _ = (a*brownianClockUnit n K)*K := by ring
         _ = 1 := by rw [prod]; field_simp
  have identity : (1+d⁻¹)/(n*K^2*h^3)+d^2/(n*K^2*h^2)+r*m/(n^2*K^2*h^4)+1/(n^2*d^2*K^2*h^4)=
      (1+d⁻¹)/R^3+(d^2/K)/(a*R^2)+(r*m/a^2)/R^4+1/((d*a)^2*R^4) := by
    dsimp only [h]
    rw [ue]
    conv_lhs => rw [ne]
    field_simp [rp.ne',ap.ne',kp.ne',dp.ne']; ring
  rw [identity]
  have t1 := div_le_div_of_nonneg_right (show 1+d⁻¹≤2 by linarith only [inv_le_one_of_one_le₀ d1]) (pow_nonneg rp.le 3)
  have t2 := div_le_div_of_nonneg_right ((div_le_div_iff₀ kp lp).mpr (by linarith only [coef]) : d^2/K≤1/lo)
    (mul_nonneg ap.le (sq_nonneg R))
  have cost : r*m/a^2≤D*X := (div_le_iff₀ (sq_pos_of_pos ap)).mpr
    ((mul_le_mul count seeds mn (mul_nonneg Dn ap.le)).trans_eq (by ring))
  have p34 := pow_le_pow_right₀ R1 (by decide : 3≤4)
  have t3 := (div_le_div_of_nonneg_right cost (pow_nonneg rp.le 4)).trans
    (div_le_div_of_nonneg_left (mul_nonneg Dn Xn) (pow_pos rp 3) p34)
  have combine : 2/R^3+D*X/R^3=(2+D*X)/R^3 := (add_div _ _ _).symm
  linarith only [t1,t2,t3,combine]
end GTAll.Prescribed
