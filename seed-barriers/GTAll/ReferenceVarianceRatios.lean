import GTAll.RetainedCenterRatios
import GTAll.ReferenceVariance

namespace GTAll.Quenched
open Filter Topology

/-- Exact cancellation of the varying threshold-two mass in the
conditional variance normalization, at the lower integer reference rank. -/
theorem normalized_reference_mass {n d q c : ℝ} (np : 0<n) (dp : 0<d) (_qp : 0<q) (cp : 0<c)
    (α h S₃ : ℝ) :
    α^2*(d/n)*h*S₃/(n/(q*d^3)) =
      c*(α/(c/d))^2*(h/(c^2*n/(q*d^4)))*(S₃/(n*d^2/c^3)) := by
  field_simp
  ring

/-- The floor at the exposed stationary rank does not alter its equivalent.
The tolerance is relative to the true positive, diverging reference scale. -/
theorem floor_ratio_at_diverging_scale {ι : Type*} {l : Filter ι} (F H : ι → ℝ)
    (scale : Tendsto H l atTop) (rank : Tendsto (fun i => F i/H i) l (𝓝 1)) :
    Tendsto (fun i => (⌊F i⌋₊:ℝ)/H i) l (𝓝 1) := by
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp scale
  have low := rank.sub inv
  rw [sub_zero] at low
  have eventual : ∀ᶠ i in l,0<H i ∧ 0<F i := by
    filter_upwards [scale.eventually_gt_atTop 0,rank.eventually (lt_mem_nhds zero_lt_one)] with i hp fr
    exact ⟨hp,(div_pos_iff.mp fr).resolve_right (fun j => hp.asymm j.2) |>.1⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low rank
  · filter_upwards [eventual] with i h
    change F i/H i-(H i)⁻¹≤_
    rw [inv_eq_one_div,←sub_div]
    apply div_le_div_of_nonneg_right _ h.1.le
    linarith only [Nat.lt_floor_add_one (F i)]
  · filter_upwards [eventual] with i h
    exact div_le_div_of_nonneg_right (Nat.floor_le h.2.le) h.1.le

/-- Along any varying environments for which the three empirical
equivalents hold, the exact dominant variance tends to c, including the
integer-floor rank. No limit of q₂ itself is required. -/
theorem reference_variance_scale_limit {ι : Type*} {l : Filter ι} (c : ℝ) (cp : 0<c)
    (n d q α F S₃ : ι → ℝ) (pos : ∀ᶠ i in l,0<n i ∧ 0<d i ∧ 0<q i)
    (slope : Tendsto (fun i => α i/(c/d i)) l (𝓝 1))
    (rank : Tendsto (fun i => F i/(c^2*n i/(q i*d i^4))) l (𝓝 1))
    (scale : Tendsto (fun i => c^2*n i/(q i*d i^4)) l atTop)
    (third : Tendsto (fun i => S₃ i/(n i*d i^2/c^3)) l (𝓝 1)) :
    Tendsto (fun i => α i^2*(d i/n i)*(⌊F i⌋₊:ℝ)*S₃ i/(n i/(q i*d i^3))) l (𝓝 c) := by
  have h := floor_ratio_at_diverging_scale F _ scale rank
  have full := (((slope.pow 2).const_mul c).mul h).mul third
  simp only [one_pow,mul_one] at full
  refine full.congr' ?_
  filter_upwards [pos] with i p
  exact (normalized_reference_mass p.1 p.2.1 p.2.2 cp (α i) (⌊F i⌋₊:ℝ) (S₃ i)).symm

end GTAll.Quenched
