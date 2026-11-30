import GTAll.DeadlineUniformPayments
import GTAll.DeadlineUniformRanks

namespace GTAll.Quenched
open Filter Topology Real

/-- The smaller original mass cap and the entire deterministic row horizon
are paid uniformly over q and the frozen center. The assumptions on a
center are its quantitative stationarity bounds and the two refined bands. -/
theorem uniform_original_mass_cap {d : ℕ → ℝ} {qmin c B J lo hi K a T : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (jp : 3≤J) (lop : 0<lo) (hip : 0<hi)
    (kn : 0≤K) (Tn : 0≤T) (small : a≤1/64) (smallc : c*a≤1/64)
    (chooseJ : 8*c≤qmin*lo*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,∀ q M₂ S₂ S₃ F k err : ℝ,qmin≤q → q≤1 →
    let p := d n/n
    let t := p^2*S₃
    let s := 1+p*S₂
    let H := B*n/(d n)^4
    let ℓ := log n
    let Δ := H/ℓ^2
    let A := H/ℓ^5
    let ρ := retainedMass s (S₂/n*k) t
    let u := ⌈F-(J-1)*Δ⌉₊
    let t₀ := c*n/(q*(d n)^3)
    let cap := ⌊(1-4/ℓ^2)*min (ρ F) t₀⌋₊
    let R := ⌈(c/qmin)*n/(d n)^3⌉₊
    0≤t → 0≤S₂/n*k → 0≤t*F → t*F≤T → lo*d n≤s-t*F → s-t*F≤hi*d n →
    M₂*p^2*ρ F*(s-t*F)=1 → |M₂/(n*q)-1|≤a/ℓ^2 → |S₂/n-1/c|≤a/ℓ^2 →
    0≤F-(J-1)*Δ → (u:ℝ)≤F → err≤K*d n*A →
    ρ u+err≤(cap:ℝ) ∧ ∀ h≤u,0≤ρ h ∧ ρ h+err≤(R:ℝ) := by
  have z := deadline_uniform_growth (64*c*(1+T)) (by positivity) pos lower upper
  have pay := deadline_uniform_small_payments (C:=1) (K:=1) Bp zero_lt_one cp hip kn pos lower upper
  have g := deadline_uniform_growth (1/c) (by positivity) pos lower upper
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ns.eventually_gt_atTop 0,z,pay,g] with n np grow close size
  obtain ⟨d2,_,l2,_,_,sd,_,_,_⟩ := grow
  have d1 : 1≤d n := by linarith only [d2]
  have dp := zero_lt_one.trans_le d1
  have lp : 0<log n := by linarith only [l2]
  have l1 : 1≤log n := by linarith only [l2]
  intro q M₂ S₂ S₃ F k err qq q1
  dsimp only
  intro tn bn tFn tF slope slope' stat two sus rn uf errmax
  have qpos := qp.trans_le qq
  have one : 1≤J := by linarith only [jp]
  have jj : 0≤J-1 := sub_nonneg.mpr one
  have cq : 8*c≤q*lo*(J-1)*B := chooseJ.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qq lop.le) jj) Bp.le)
  have closeρ := refined_stationary_cap np cp qpos dp l1 small smallc sd tFn tF two sus stat
  have gap := cap_displacement_payment np dp lp qpos Bp one slope cq
  have basic : c*n/(d n)^3≤c*n/(q*(d n)^3) := div_le_div_of_nonneg_left (by positivity)
    (mul_pos qpos (pow_pos dp 3)) (mul_le_of_le_one_left (pow_pos dp 3).le q1)
  have base := div_le_div_of_nonneg_right basic (sq_nonneg (log n))
  have rounding := (add_le_add slope' errmax).trans (close.2.2.trans base)
  have qty := size.2.2.2.2.2.2.1
  have pre := mul_le_mul_of_nonneg_left qty cp.le
  have size₁ : 1≤(c*n/(d n)^4)/(log n)^2 := by
    convert pre using 1 <;> field_simp
  have direction := div_le_div_of_nonneg_left (by positivity : 0≤c*(n:ℝ)) (pow_pos dp 3)
    (pow_le_pow_right₀ d1 (by decide : 3≤4))
  have large := size₁.trans ((div_le_div_of_nonneg_right direction (sq_nonneg _)).trans base)
  have inside := nominal_upper_mass_inside_cap tn ((mul_pos lop dp).le.trans slope) rn lp
    (show 0≤c*n/(q*(d n)^3) by positivity) closeρ gap rounding large
  have span : c*n/(q*(d n)^3)≤(c/qmin)*n/(d n)^3 := by
    apply (div_le_div_of_nonneg_left (by positivity) (mul_pos qp (pow_pos dp 3))
      (mul_le_mul_of_nonneg_right qq (pow_pos dp 3).le)).trans_eq
    ring
  exact ⟨inside,capped_early_mass _ tn bn uf ((mul_pos lop dp).le.trans slope) l2
    (by positivity) (span.trans (Nat.le_ceil _)) inside⟩

end GTAll.Quenched
