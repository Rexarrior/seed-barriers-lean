import GTAll.QueueConcentration
import GTAll.TypedIntervalDrifts
import GTAll.ClockTileTimes

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks GTAll.ERCenter
set_option autoImplicit false
variable {V : Type*} [Fintype V]

/-- The centering term occurring literally in the concentration event is the
    deterministic queue drift, for the same seed size and all original laws. -/
theorem centered_drift (deg : V → ℕ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (a : ℕ) {u : ℝ} (up : 0≤u) (hm : 0<∑ i,(deg i:ℝ)) :
    let M := ∑ i,(deg i:ℝ)
    let α := a/(Fintype.card V:ℝ)
    let z := hitProb u
    M*Real.exp (-2*u)-meanProfile deg ν a u=
      M*(1-z)*(α+(1-α)*vertexResponse deg (fun i => thresholdCDF (ν i)) z-z) := by
  dsimp only
  have row (i) : rowMean deg ν u i=GTAll.Rows.bin (hitProb u) (deg i)
      (fun k => ((deg i:ℝ)-k)*(1-thresholdCDF (ν i) k)) :=
    (inactive_mean _ up _).trans (weighted_failures _ _ _).symm
  unfold meanProfile; simp_rw [row]
  exact (expected_drift deg (fun i => thresholdCDF (ν i)) (a/(Fintype.card V:ℝ)) u hm).2

/-- Converts the three signed deterministic margins to the units of the
    stopped queue with one fixed budget coefficient on every tile. -/
theorem queue_margin_units {β γ k a f : ℝ} (β1 : β<1) (gp : 0<γ) (kp : 0<k)
    (ap : 0<a) (fp : 0<f) :
    ∃ ρ : ℝ,0<ρ ∧ ∀ {n d A α K z F s : ℝ},0<n → 0<d → z≤β → 0≤α → F≤1 →
      a/d^4≤A → k*d^2≤K →
      let h := α+(1-α)*F-z
      let D := n*d*(1-z)*h
      (h≤ -γ*A/4 → D≤ -8*(ρ*n/d^3)) ∧
      (γ*A/8≤h → 8*(ρ*n/d^3)≤D) ∧
      (0≤s → s≤z → K*z^2/8≤F-z → 8*(ρ*n*d^3*s^2)≤D) ∧
      (f≤F-z → 8*(ρ*n*d)≤D) := by
  let c := min (γ*a/8) (min (k/8) f)
  have cp : 0<c := lt_min (by positivity) (lt_min (by positivity) fp)
  let ρ := (1-β)*c/8
  have rp : 0<ρ := div_pos (mul_pos (sub_pos.mpr β1) cp) (by norm_num)
  refine ⟨ρ,rp,?_⟩
  intro n d A α K z F s np dp zb αp range al kl
  dsimp only
  let h := α+(1-α)*F-z
  have one : 0<1-z := sub_pos.mpr (zb.trans_lt β1)
  have scale := mul_le_mul_of_nonneg_left (sub_le_sub_left zb 1) (mul_nonneg np.le dp.le)
  have ca : c≤γ*a/8 := min_le_left _ _
  have ck : c≤k/8 := (min_le_right _ _).trans (min_le_left _ _)
  have cf : c≤f := (min_le_right _ _).trans (min_le_right _ _)
  have hf : F-z≤h := by dsimp [h]; nlinarith only [mul_nonneg αp (sub_nonneg.mpr range)]
  have lower {x : ℝ} (xp : 0≤x) (b : x≤h) : n*d*(1-β)*x≤n*d*(1-z)*h :=
    mul_le_mul scale b xp (mul_nonneg (mul_nonneg np.le dp.le) one.le)
  have e := div_le_div_of_nonneg_right ca (pow_nonneg dp.le 4)
  have b : c/d^4≤γ*A/8 := by nlinarith only [e,mul_le_mul_of_nonneg_left al gp.le,
    show γ*a/8/d^4=γ*(a/d^4)/8 by ring]
  have posA := (div_pos ap (pow_pos dp 4)).trans_le al
  have id : n*d*(1-β)*(c/d^4)=8*(ρ*n/d^3) := by dsimp [ρ]; field_simp; ring
  constructor
  · intro neg
    have q : c/d^4≤ -h := by linarith only [neg,b,mul_nonneg gp.le posA.le]
    have e' := mul_le_mul scale q (div_nonneg cp.le (pow_nonneg dp.le _)) (by positivity : 0≤n*d*(1-z))
    rw [id] at e'; linarith
  constructor
  · intro hi; rw [←id]; exact lower (by positivity) (b.trans hi)
  constructor
  · intro sp sz m
    have q := pow_le_pow_left₀ sp sz 2
    have t := mul_le_mul kl q (sq_nonneg _) ((mul_nonneg kp.le (sq_nonneg d)).trans kl)
    have h' : c*d^2*s^2≤h := by nlinarith only [mul_le_mul_of_nonneg_right ck (by positivity : 0≤d^2*s^2),t,m,hf]
    convert lower (by positivity : 0≤c*d^2*s^2) h' using 1; dsimp [ρ]; ring
  · intro late
    convert lower cp.le (cf.trans (late.trans hf)) using 1; dsimp [ρ]; ring

end GTAll.ClockMargins
