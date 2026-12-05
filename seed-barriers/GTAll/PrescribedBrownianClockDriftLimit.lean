import GTAll.PrescribedPhysicalQuadraticCoordinates
import GTAll.PrescribedWindowTrueClockDrift
namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory GTAll.Clocks GTAll.ClockMargins

/-- The physical drift at arbitrary converging positions in a fixed
Brownian clock interval. The hypotheses in this transfer are finite
Taylor coefficient bounds for the original responses. No hypothesis
is imposed on the limiting queue or drift. -/
theorem brownian_clock_drift_from_jets (d A B M : ℕ → ℝ) (F : ℕ → ℝ → ℝ)
    (s : ℕ → ℝ) (R s₀ x ℓ : ℝ) (k : ℕ → ℕ) (ss : ∀ᶠ n in atTop,s n∈Icc 0 R)
    (sLim : Tendsto s atTop (𝓝 s₀))
    (jets : ∀ᶠ n in atTop,0<d n ∧ 0<A n ∧ 0≤M n ∧ ContDiff ℝ 3 (F n) ∧ F n 0=0 ∧
      deriv (F n) 0=1-B n ∧ iteratedDeriv 2 (F n) 0=A n ∧ ∀ z∈Icc 0 1,|iteratedDeriv 3 (F n) z|≤M n) :
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    Tendsto (fun n : ℕ => a n/n) atTop (𝓝 0) → Tendsto u atTop (𝓝 0) →
    Tendsto (fun n => (M n/A n)*u n) atTop (𝓝 0) →
    Tendsto (fun n => (k n:ℝ)/a n) atTop (𝓝 x) → Tendsto (fun n => B n*a n) atTop (𝓝 ℓ) →
    let z n := hitProb (s n*u n)
    Tendsto (fun n : ℕ => (n:ℝ)*d n*(1-z n)*GTAll.drift (F n) (k n/n) (z n)/(d n*a n))
      atTop (𝓝 (x-ℓ*s₀+s₀^2/2)) := by
  intro a u an un rem height slope z
  let y n := z n/u n
  let Q (n : ℕ) := (n:ℝ)/a n*(F n (z n)-z n)
  let model n := -(B n*a n)*y n+(y n)^2/2
  have up : ∀ᶠ n : ℕ in atTop,0<(n:ℝ) ∧ 0<a n ∧ 0<u n := by
    filter_upwards [jets,eventually_gt_atTop (0:ℕ)] with n facts nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have units := brownian_units np facts.2.1
    exact ⟨np,units.1,units.2.1⟩
  have approx (S T U : ℕ → ℝ) (w : ℝ) (base : Tendsto T atTop (𝓝 w)) (err : Tendsto U atTop (𝓝 0))
      (bound : ∀ᶠ n in atTop,|S n-T n|≤U n) : Tendsto S atTop (𝓝 w) := by
    have diff : Tendsto (fun n => S n-T n) atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (.of_forall (fun _ => abs_nonneg _)) bound err)
    simpa only [sub_add_cancel,zero_add] using diff.add base
  have yLim : Tendsto y atTop (𝓝 s₀) := by
    apply approx _ s (fun n => u n*R^2) _ sLim (by simpa using un.mul_const (R^2))
    filter_upwards [ss,up] with n within good
    exact (compact_time_coordinate good.2.2 within).2.2
  have QLim : Tendsto Q atTop (𝓝 (-ℓ*s₀+s₀^2/2)) := by
    apply approx _ model (fun n => M n/A n*u n*R^3/2) _ ((slope.neg.mul yLim).add ((yLim.pow 2).div_const 2))
      (by simpa using (rem.mul_const (R^3)).div_const 2)
    filter_upwards [jets,ss,up] with n facts within good
    obtain ⟨_,kp,mp,sm,zero,one,two,three⟩ := facts
    exact physical_quadratic_remainder good.1 kp mp (F n) sm zero one two three within
  have zLim : Tendsto z atTop (𝓝 0) := by
    apply (show Tendsto (fun n => y n*u n) atTop (𝓝 0) by simpa using yLim.mul un).congr'
    filter_upwards [up] with n h
    exact div_mul_cancel₀ _ h.2.2.ne'
  have fLim : Tendsto (fun n => F n (z n)) atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ => z n+(a n/n)*Q n) atTop (𝓝 0) by simpa using zLim.add (an.mul QLim)).congr'
    filter_upwards [up] with n h
    dsimp only [Q]; field_simp [h.1.ne',h.2.1.ne']; ring
  have raw := ((tendsto_const_nhds (x:=1)).sub zLim).mul ((height.add QLim).sub (height.mul fLim))
  have lim : Tendsto (fun n : ℕ => (1-z n)*((k n:ℝ)/a n+Q n-(k n:ℝ)/a n*F n (z n))) atTop
      (𝓝 (x-ℓ*s₀+s₀^2/2)) := by
    convert raw using 1; ring
  apply lim.congr'
  filter_upwards [up,jets] with n h j
  dsimp only [GTAll.drift,Q]
  field_simp [h.1.ne',h.2.1.ne',j.1.ne']; ring
end GTAll.Prescribed
