import GTAll.CompensatedGap
import GTAll.BernsteinScalar

namespace GTAll.Clocks

open MeasureTheory Set

/-- The manuscript's jump bound and continuous-time bracket bound from a
    preterminal intensity in [0,M]. Values at the stopped endpoint do not enter. -/
theorem stopped_bracket_bound (W : ℝ → ℝ) {u r M : ℝ} (hu : 0≤u) (ur : u≤r) (hM : 0≤M)
    (rangeW : ∀ s∈Ioo 0 u,W s∈Icc 0 M)
    (hi : IntervalIntegrable (fun s => (2*Real.exp (2*s))^2*W s) volume 0 u) :
    (∀ s≤r,|2*Real.exp (2*s)|≤2*Real.exp (2*r)) ∧
    (∫ s in (0:ℝ)..u,(2*Real.exp (2*s))^2*W s)≤4*Real.exp (4*r)*M*r := by
  have jump (s : ℝ) (hs : s≤r) : |2*Real.exp (2*s)|≤2*Real.exp (2*r) := by
    rw [abs_of_nonneg (by positivity)]; gcongr
  refine ⟨jump,?_⟩
  let K := 4*Real.exp (4*r)*M
  have eq : (2*Real.exp (2*r))^2=4*Real.exp (4*r) := by
    rw [show 4*r=2*r+2*r by ring,Real.exp_add]; ring
  have bound (s : ℝ) (hs : s∈Ioo 0 u) : (2*Real.exp (2*s))^2*W s≤K := by
    have sq : (2*Real.exp (2*s))^2≤(2*Real.exp (2*r))^2 := by gcongr; exact hs.2.le.trans ur
    calc _ ≤ (2*Real.exp (2*r))^2*W s := mul_le_mul_of_nonneg_right sq (rangeW s hs).1
         _ ≤ K := by rw [eq]; exact mul_le_mul_of_nonneg_left (rangeW s hs).2 (by positivity)
  apply (intervalIntegral.integral_mono_on_of_le_Ioo hu hi intervalIntegrable_const bound).trans
  rw [intervalIntegral.integral_const]; simp only [sub_zero,smul_eq_mul]
  have k0 : 0≤K := by dsimp [K]; positivity
  exact (mul_le_mul_of_nonneg_right ur k0).trans_eq (mul_comm _ _)

/-- Upper bound for the compensating exponential cumulant along a stopped
    trace. Input requirements are range and integrability of the stated functions. -/
theorem stopped_cumulant_bound (W X : ℝ → ℝ) {u r M B θ : ℝ} (hu : 0≤u) (ur : u≤r)
    (m0 : 0≤M) (t0 : 0≤θ) (small : θ*B<3) (b0 : 0≤B)
    (rangeW : ∀ s∈Ioo 0 u,W s∈Icc 0 M) (jump : ∀ s∈Ioo 0 u,|X s|≤B)
    (hi : IntervalIntegrable (fun s => W s*(Real.exp (θ*X s)-1-θ*X s)) volume 0 u) :
    (∫ s in (0:ℝ)..u,W s*(Real.exp (θ*X s)-1-θ*X s))≤θ^2*(B^2*M*r)/(2*(1-θ*B/3)) := by
  let den := 2*(1-θ*B/3)
  have dp : 0<den := by dsimp [den]; linarith
  let K := M*((θ*B)^2/den)
  have k0 : 0≤K := mul_nonneg m0 (div_nonneg (sq_nonneg _) dp.le)
  have bound (s : ℝ) (hs : s∈Ioo 0 u) : W s*(Real.exp (θ*X s)-1-θ*X s)≤K := by
    have absx := jump s hs
    have exp := GTAll.Concentration.exponential_remainder (θ*X s) (θ*B) (mul_le_mul_of_nonneg_left ((le_abs_self _).trans absx) t0) small
    have sq : (θ*X s)^2≤(θ*B)^2 := by
      rw [mul_pow,mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg θ)
      simpa using (sq_le_sq₀ (abs_nonneg _) b0).mpr absx
    have localBound : Real.exp (θ*X s)-1-θ*X s≤(θ*B)^2/den := by
      apply le_trans _ (div_le_div_of_nonneg_right sq dp.le)
      dsimp [den]; linarith
    exact (mul_le_mul_of_nonneg_left localBound (rangeW s hs).1).trans
      (mul_le_mul_of_nonneg_right (rangeW s hs).2 (div_nonneg (sq_nonneg _) dp.le))
  apply (intervalIntegral.integral_mono_on_of_le_Ioo hu hi intervalIntegrable_const bound).trans
  rw [intervalIntegral.integral_const]; simp only [sub_zero,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ur k0).trans_eq
  dsimp [K,den]; ring

end GTAll.Clocks
