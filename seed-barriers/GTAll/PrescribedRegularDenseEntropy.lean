import GTAll.PrescribedRegularInternalWitness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
namespace GTAll.Prescribed
open Finset Real

/-- Entropy cost of choosing the original m vertices, derived from one
term in the binomial expansion at m/n, uniformly for every 1 ≤ m ≤ n. -/
theorem vertex_subset_entropy (n m : ℕ) (pos : 0<m) (mn : m≤n) :
    (n.choose m:ℝ) ≤ exp ((m:ℝ)*(1+log ((n:ℝ)/m))) := by
  have mp : 0<(m:ℝ) := by exact_mod_cast pos
  have np : 0<(n:ℝ) := by exact_mod_cast pos.trans_le mn
  let u := (m:ℝ)/n
  have up : 0<u := div_pos mp np
  have member : m∈range (n+1) := mem_range.mpr (by omega)
  have term : u^m*(n.choose m:ℝ)≤(u+1)^n := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact single_le_sum (f:=fun i => u^i*(n.choose i:ℝ)) (fun _ _ => by positivity) member
  have maxterm := term.trans (pow_le_pow_left₀ (by positivity : 0≤u+1) (add_one_le_exp _) n)
  rw [←exp_nat_mul,show (n:ℝ)*u=m by dsimp only [u]; field_simp] at maxterm
  have flip : exp (((m:ℝ)*(1+log ((n:ℝ)/m)))) =
      exp (m:ℝ)/u^m := by
    rw [show (m:ℝ)*(1+log ((n:ℝ)/m))=m+((m:ℝ)*log ((n:ℝ)/m)) by ring,exp_add,exp_nat_mul,
      exp_log (div_pos np mp),show (n:ℝ)/m=u⁻¹ by dsimp [u]; rw [inv_div],inv_pow,div_eq_mul_inv]
  rw [flip]
  exact (le_div_iff₀ (pow_pos up _)).mpr ((mul_comm ..).trans_le maxterm)

/-- Quantitative dense-subset exponent after paying for the vertices and
for every selection of internal stubs. The remaining penalty is proportional
to dm log(n/m), even for d diverging arbitrarily slowly. -/
theorem regular_dense_entropy_price (n d m k : ℕ) (mp : 0<m) (mn : m≤n) (dp : 0<d)
    (room : 2*k≤m*d) {γ : ℝ} (_gn : 0≤γ)
    (ranks : γ*(d:ℝ)*m≤(k:ℝ)-m)
    (small : 2*(1+log 2)≤γ*log ((n:ℝ)/m)) :
    (n.choose m:ℝ)*((m*d).choose (2*k):ℝ)*(((2*k:ℕ):ℝ)/((n:ℝ)*d))^k ≤
      exp (-(γ/2)*(d:ℝ)*m*log ((n:ℝ)/m)) := by
  have mpos : 0<(m:ℝ) := by exact_mod_cast mp
  have npos : 0<(n:ℝ) := by exact_mod_cast mp.trans_le mn
  have dpos : 0<(d:ℝ) := by exact_mod_cast dp
  let l := log ((n:ℝ)/m)
  have ln : 0≤l := log_nonneg ((one_le_div mpos).mpr (by exact_mod_cast mn))
  have left := vertex_subset_entropy n m mp mn
  have right : ((m*d).choose (2*k):ℝ)≤exp (((d:ℝ)*m)*log 2) := by
    rw [mul_comm (d:ℝ),←Nat.cast_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (single_le_sum (f:=fun i => (m*d).choose i) (fun _ _ => Nat.zero_le _)
      (show 2*k∈range (m*d+1) from mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose _)
  have frac : ((2*k:ℕ):ℝ)/((n:ℝ)*d)≤(m:ℝ)/n := by
    apply (div_le_div_iff₀ (mul_pos npos dpos) npos).mpr
    have r : ((2*k:ℕ):ℝ)≤(m:ℝ)*d := by exact_mod_cast room
    exact (mul_le_mul_of_nonneg_right r npos.le).trans_eq (by ring)
  have inverse : (m:ℝ)/n=exp (-l) := by dsimp only [l]; rw [exp_neg,exp_log (div_pos npos mpos),inv_div]
  have bound := mul_le_mul (mul_le_mul left right (Nat.cast_nonneg _) (exp_pos _).le)
    (pow_le_pow_left₀ (by positivity) frac k) (by positivity) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  apply bound.trans
  rw [inverse,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
  change (m:ℝ)*(1+l)+d*m*log 2+k*(-l)≤-(γ/2)*d*m*l
  have a : (m:ℝ)≤d*m := by exact_mod_cast (Nat.le_mul_of_pos_left m dp)
  nlinarith only [a,mul_le_mul_of_nonneg_right ranks ln,
    mul_le_mul_of_nonneg_right small (mul_nonneg dpos.le mpos.le)]
end GTAll.Prescribed
