import GTAll.DeadlineAllClaims

namespace GTAll.Quenched
open Real Filter Topology

/-- The same physical deadline error is superpolynomial even if the fixed
exponent j in the manuscript is taken to be any real number. -/
theorem deadline_error_decay_real {d : ℕ → ℝ} {C c₇ c₈ : ℝ} (Cp : 0≤C) (p₇ : 0<c₇) (p₈ : 0<c₈)
    (pos : ∀ᶠ n in atTop,0<d n)
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (j : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^j*(C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
      C*exp (-c₈*n/((d n)^4*(log n)^2)))) atTop (𝓝 0) := by
  let η (n : ℕ) := C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
    C*exp (-c₈*n/((d n)^4*(log n)^2))
  have sign (n : ℕ) : 0≤η n := by dsimp only [η]; positivity
  have top := deadline_error_decay C c₇ c₈ p₇ p₈ pos upper ⌈j⌉₊
  apply squeeze_zero' _ _ top
  · exact Eventually.of_forall (fun n => mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (sign n))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    apply mul_le_mul_of_nonneg_right _ (sign n)
    rw [←Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil j)

end GTAll.Quenched
