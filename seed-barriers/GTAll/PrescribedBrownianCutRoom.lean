import GTAll.PrescribedLateComparisonScale
import GTAll.ClockContinuity
namespace GTAll.Prescribed
open Real GTAll.Clocks

/-- The intermediate deterministic drift already dominates a bounded
signed Brownian deficit once the physical time is a large multiple of u0. -/
theorem brownian_cut_margin_and_budget {n K a u h b L X : ℝ}
    (np : 0<n) (kp : 0<K) (ap : 0<a) (up : 0<u) (ku : K*u=1/a) (nu : n*u=a^2)
    (deficit : |b*a|≤L) (start : max 1 (16*L)*u≤h) (late : h≤1) (seed : X≤a) :
    8*max b 0/K≤hitProb h ∧ X*a≤n*h := by
  have hu := (mul_le_mul_of_nonneg_right (le_max_left 1 (16*L)) up.le).trans start
  simp only [one_mul] at hu
  have hp := up.trans_le hu
  have Ln : 0≤L := (abs_nonneg _).trans deficit
  have signed : max b 0*a≤L := by
    rcases le_total b 0 with neg|pos
    · simpa only [max_eq_right neg,zero_mul] using Ln
    · simpa only [max_eq_left pos] using (le_abs_self _).trans deficit
  have balance : a*u=1/K := by
    apply (eq_div_iff kp.ne').mpr
    calc a*u*K = a*(K*u) := by ring
         _ = 1 := by rw [ku]; field_simp
  have upper : 16*(max b 0/K)≤h := by
    calc 16*(max b 0/K) = 16*(max b 0*a)*u := by rw [show 16*(max b 0*a)*u=16*(max b 0)*(a*u) by ring,balance]; ring
         _ ≤ 16*L*u := by gcongr
         _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right 1 (16*L)) up.le).trans start
  have expb : exp (-h)≤1/(1+h) := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp h])
  have half : h/2≤1-1/(1+h) := by
    have den : 0<1+h := by positivity
    calc h/2 ≤ h/(1+h) := div_le_div_of_nonneg_left hp.le den (by linarith only [late])
         _ = 1-1/(1+h) := by field_simp [den.ne']
  constructor
  · change 8*max b 0/K≤1-exp (-h)
    rw [mul_div_assoc]
    linarith only [upper,half,expb]
  · exact (mul_le_mul_of_nonneg_right seed ap.le).trans ((by rw [←sq,←nu]; exact mul_le_mul_of_nonneg_left hu np.le) : a*a≤n*h)
end GTAll.Prescribed
