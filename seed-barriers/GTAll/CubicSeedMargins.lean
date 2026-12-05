import GTAll.CubicMiddle
import GTAll.SeedRounding

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ERFixedMargin
set_option autoImplicit false

/-- Uniform margins at the paper's exact rounded deterministic reference
    seed counts, for every sign of the quadratic coefficient. -/
theorem reference_drifts {c M d T B K L γ n s : ℝ} {F : ℝ → ℝ} (center : Certificate c M T d B K L F s)
    (cp : 0<c) (dp : 0<d) (np : 0<n) (gp : 0<γ) (g1 : γ≤1) (small : M/d≤γ*c/4) :
    let H := A B K L/d^3
    let lo := (lowerReference (n*H) γ:ℝ)/n
    let hi := (upperReference (n*H) γ:ℝ)/n
    drift F lo s≤ -(γ*c/(8*d^3)) ∧
      ∀ z∈I T d,γ*c/(8*d^3)≤drift F hi z := by
  let H := A B K L/d^3
  have scale : 0<d^3 := pow_pos dp 3
  have Hp : 0≤n*H := mul_nonneg np.le (div_nonneg (cp.le.trans center.A_band.1) scale.le)
  obtain ⟨lo,_,hi,_,_,_⟩ := reference_rounding Hp gp.le g1
  have low : (lowerReference (n*H) γ:ℝ)/n≤(1-γ/2)*H := (div_le_iff₀ np).mpr (by nlinarith only [lo])
  have high : (1+γ/2)*H≤(upperReference (n*H) γ:ℝ)/n := (le_div_iff₀ np).mpr (by nlinarith only [hi])
  have clip := abs_le.mp center.height_error
  have mass := mul_le_mul_of_nonneg_left center.A_band.1 gp.le
  have scaled : H*d^3=A B K L := div_mul_cancel₀ _ scale.ne'
  have shifted := congrArg (fun z : ℝ => γ*z) scaled
  dsimp only at shifted
  have lmargin : γ*c/(4*d^3)≤barrier F s-(1-γ/2)*H := by
    apply (div_le_iff₀ (by positivity : 0<4*d^3)).mpr
    nlinarith only [clip.1,small,mass,scaled,shifted]
  have hmargin : γ*c/(4*d^3)≤(1+γ/2)*H-barrier F s := by
    apply (div_le_iff₀ (by positivity : 0<4*d^3)).mpr
    nlinarith only [clip.2,small,mass,scaled,shifted]
  have inside : s∈I T d := ⟨center.peak.interior.1.le,center.peak.interior.2.le⟩
  have pos : 0≤γ*c/(4*d^3) := by positivity
  dsimp only
  constructor
  · have den := (center.response s inside).2.2
    rw [drift_factor F _ s (by linarith)]
    have h := mul_le_mul den (show γ*c/(4*d^3)≤barrier F s-(lowerReference (n*H) γ:ℝ)/n by linarith) pos (by linarith : 0≤1-F s)
    convert (neg_le_neg h) using 1 <;> ring
  · intro z hz
    have den := (center.response z hz).2.2
    have mx : barrier F z≤barrier F s := by
      rcases eq_or_ne z s with rfl|hn
      · exact le_rfl
      · exact (center.peak.maximum z hz hn).le
    rw [drift_factor F _ z (by linarith)]
    have h := mul_le_mul den (show γ*c/(4*d^3)≤(upperReference (n*H) γ:ℝ)/n-barrier F z by linarith) pos (by linarith : 0≤1-F z)
    convert h using 1; ring
end GTAll.CubicPassage
