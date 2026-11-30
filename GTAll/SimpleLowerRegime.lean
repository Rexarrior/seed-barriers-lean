import GTAll.LopsidedSimplicity
import GTAll.SimplicityLower

namespace GTAll.Enumeration
open Filter
open scoped Topology
set_option autoImplicit false

/-- Unconditional second conclusion on the very same physical probability
    used for the manuscript's first, sharper logarithmic assertion. -/
theorem unconditional_simple_lower (D : ℕ → PairingInstance) (positive : ∀ᶠ i in atTop,1≤(D i).maximum)
    (growth : Tendsto (fun i => ((D i).maximum:ℝ)^3/(D i).total) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,Real.exp (-24*((D i).maximum:ℝ)^2)≤(D i).simpleMass := by
  have lim := growth.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/320))
  filter_upwards [enumeration_regime D positive growth,lim] with i band gap
  let a := D i
  have h := (div_lt_iff₀ band.1).mp gap
  have mx : 1≤(a.maximum:ℝ) := by exact_mod_cast band.2.1
  have cmp : (a.maximum:ℝ)^2≤(a.maximum:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left mx (sq_nonneg (a.maximum:ℝ))]
  change (a.maximum:ℝ)^3<1/320*a.total at h
  have s : 320*(a.maximum:ℝ)^2≤a.total := by linarith only [cmp,h]
  apply direct_physical_lower a band.2.1
  unfold PairingInstance.total at s
  exact_mod_cast s

theorem unconditional_initial_lower (D : ℕ → PairingInstance) (d : ℕ → ℝ) {C : ℝ} (cp : 0<C)
    (mx : ∀ᶠ i in atTop,1≤(D i).maximum)
    (growth : Tendsto (fun i => ((D i).maximum:ℝ)^3/(D i).total) atTop (𝓝 0))
    (envelope : ∀ᶠ i in atTop,((D i).maximum:ℝ)≤C*d i) :
    ∃ A : ℝ,0<A ∧ ∀ᶠ i in atTop,Real.exp (-A*d i^2)≤(D i).simpleMass := by
  refine ⟨24*C^2,by positivity,?_⟩
  filter_upwards [unconditional_simple_lower D mx growth,envelope] with i lower band
  apply (Real.exp_le_exp.mpr ?_).trans lower
  have s := pow_le_pow_left₀ (Nat.cast_nonneg _) band 2
  rw [mul_pow] at s; linarith

end GTAll.Enumeration
