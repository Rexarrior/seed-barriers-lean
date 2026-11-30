import GTAll.PrescribedWindowGaussianScales

namespace GTAll.Prescribed
open Real

/-- Exact link between the two window normalizations for every positive
finite n, K, b. No limit is involved in either identity. -/
theorem exact_window_units {n K b : ℝ} (np : 0<n) (kp : 0<K) (bp : 0<b) :
    let a := (n/K)^((3:ℝ)⁻¹)
    let lam := b*a
    let t := b/K
    let w := sqrt (n*t)
    n*b^3/K=lam^3 ∧ w/a=sqrt lam := by
  intro a lam t w
  have ap : 0<a := rpow_pos_of_pos (div_pos np kp) _
  have p := mul_pos np (div_pos bp kp)
  have lp : 0<lam := mul_pos bp ap
  have ac : a^3=n/K := rpow_inv_natCast_pow (div_pos np kp).le (by decide : 3≠0)
  have ws : w^2=n*t := sq_sqrt p.le
  constructor
  · dsimp only [lam]; rw [mul_pow,ac]; ring
  · apply (pow_left_inj₀ (div_nonneg (sqrt_nonneg _) ap.le) (sqrt_nonneg _) (by decide : 2≠0)).mp
    rw [div_pow,ws,sq_sqrt lp.le]
    apply (div_eq_iff (pow_ne_zero 2 ap.ne')).mpr
    dsimp only [t,lam]
    calc n*(b/K) = b*(n/K) := by ring
         _ = b*a^3 := by rw [ac]
         _ = b*a*a^2 := by ring

end GTAll.Prescribed
