import GTAll.ConditionalProfile

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks GTAll.Path
open Classical

/-- Scaling of the finite conditional mean-profile bound on the
    environment band. The S₄ contribution is kept linear, so it can
    be integrated without a uniform environment-by-environment bound. -/
theorem profile_band_payment {a n d B H S₂ S₃ S₄ : ℝ}
    (np : 0<n) (dp : 0<d) (Bp : 0≤B) (a₀ : 0≤a) (h₀ : 0≤H)
    (s₂ : 0≤S₂) (s₃ : 0≤S₃) (s₄ : 0≤S₄)
    (seed : a≤B/d^4) (ranks : H≤B*n/d^4) (two : S₂≤B*n) (three : S₃≤B*n*d^2) :
    let p := d/n
    Real.sqrt (a*S₃)+a^2*S₃/2+a*p*H*S₃+p^2*H*S₂/2+(p*H)^3*S₄/6 ≤
      B*Real.sqrt n/d+(B^3*n/d^6)/2+B^3*n/d^5+B^2/(2*d^2)+(B/d^3)^3*S₄/6 := by
  let p := d/n
  have p₀ : 0≤p := div_nonneg dp.le np.le
  have cap : p*H≤B/d^3 := (mul_le_mul_of_nonneg_left ranks p₀).trans_eq (by dsimp [p]; field_simp; ring)
  have var : a*S₃≤B^2*n/d^2 := (mul_le_mul seed three s₃ (by positivity)).trans_eq (by field_simp; ring)
  have rt : Real.sqrt (a*S₃)≤B*Real.sqrt n/d := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,var.trans_eq ?_⟩
    rw [div_pow,mul_pow,Real.sq_sqrt np.le]
  have bias : a^2*S₃≤B^3*n/d^6 :=
    (mul_le_mul (pow_le_pow_left₀ a₀ seed 2) three s₃ (by positivity)).trans_eq (by field_simp; ring)
  have base : a*(p*H)*S₃≤B^3*n/d^5 :=
    (mul_le_mul (mul_le_mul seed cap (mul_nonneg p₀ h₀) (by positivity)) three s₃ (by positivity)).trans_eq
      (by field_simp; ring)
  have pair : (p*(p*H))*S₂≤B^2/d^2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left cap p₀) two s₂ (by positivity)).trans_eq
      (by dsimp [p]; field_simp; ring)
  have last := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg p₀ h₀) cap 3) s₄
  have hp2 : p^2*H=p*(p*H) := by ring
  change Real.sqrt (a*S₃)+a^2*S₃/2+a*p*H*S₃+p^2*H*S₂/2+(p*H)^3*S₄/6 ≤ _
  rw [hp2,show a*p*H=a*(p*H) by ring]
  have denom : B^2/(2*d^2)=(B^2/d^2)/2 := by ring
  rw [denom]
  linarith only [rt,bias,base,pair,last]

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
local instance conditionalProfileRatesFinsetSpace : MeasurableSpace (Finset V) := ⊤
local instance conditionalProfileRatesFinsetDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- At a fixed realized component partition the budget may be chosen
    from the environment before drawing an exact uniform seed set. -/
theorem profile_band_seed_average (k : ℕ) (hk : k≤Fintype.card V) (A : C → Finset V)
    (off : ∀ c d,c≠d → Disjoint (A c) (A d)) (H : ℕ) {d B : ℝ}
    (np : 0<(Fintype.card V:ℝ)) (dp : 0<d) (Bp : 0≤B)
    (p1 : d/(Fintype.card V:ℝ)≤1)
    (seed : (k:ℝ)/(Fintype.card V:ℝ)≤B/d^4) (ranks : (H:ℝ)≤B*(Fintype.card V:ℝ)/d^4)
    (two : (∑ c : C,((A c).card:ℝ)^2)≤B*(Fintype.card V:ℝ))
    (three : (∑ c : C,((A c).card:ℝ)^3)≤B*(Fintype.card V:ℝ)*d^2) :
    let n := (Fintype.card V:ℝ)
    let γ := (k:ℝ)/n
    (∫ s,running (profileError A (d/n) γ s) H ∂seeds k hk) ≤ B*Real.sqrt n/d+
      (B^3*n/d^6)/2+B^3*n/d^5+B^2/(2*d^2)+(B/d^3)^3*(∑ c : C,((A c).card:ℝ)^4)/6 := by
  have fin := fixed_environment_profile k hk A off H (div_nonneg dp.le np.le) p1
  exact fin.trans (profile_band_payment np dp Bp (by positivity) (Nat.cast_nonneg H)
    (sum_nonneg (fun _ _ => by positivity)) (sum_nonneg (fun _ _ => by positivity))
    (sum_nonneg (fun _ _ => by positivity)) seed ranks two three)

end GTAll.Quenched
