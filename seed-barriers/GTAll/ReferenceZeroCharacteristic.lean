import GTAll.ConditionalCenterCancellation
import GTAll.ReferenceObservedEnvironment

namespace GTAll.Quenched
open MeasureTheory Filter Topology GTAll.GaussianLimit

/-- Transfer matching of the environmental phase to the *integer*
deterministic budget. The two characteristic limits are separate obligations
for the first successful prefix, with the same nonvanishing Gaussian limit. -/
theorem deterministic_floor_after_center_cancellation {Ω : ℕ → Type*}
    [∀ n,MeasurableSpace (Ω n)] (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)]
    (C w : ℕ → ℝ) (k : ∀ n,Ω n → ℝ) (km : ∀ n,Measurable (k n))
    (x : ℝ) (wide : Tendsto w atTop atTop) (feasible : ∀ᶠ n in atTop,0≤C n+x*w n)
    (law : ∀ n,Ω n → Measure ℝ) [∀ n e,IsProbabilityMeasure (law n e)]
    (hm : ∀ n t,Measurable (fun e => charFun (law n e) t)) (γ : ℝ → ℂ) (nonzero : ∀ t,γ t≠0)
    (conditional : ∀ t,Tendsto (fun n => ∫ e,‖charFun (law n e) t-γ t‖ ∂P n) atTop (𝓝 0))
    (joint : ∀ t,Tendsto (fun n => ∫ e,Complex.exp (((t*((k n e-C n)/w n):ℝ):ℂ)*Complex.I)*
      charFun (law n e) t ∂P n) atTop (𝓝 (γ t))) :
    Tendsto (fun e : (n : ℕ) × Ω n => (((⌊C e.1+x*w e.1⌋₊:ℕ):ℝ)-k e.1 e.2)/w e.1)
      (environmentFilter P) (𝓝 x) := by
  let V n (e : Ω n) := (k n e-C n)/w n
  have zero : Tendsto (fun e : (n : ℕ) × Ω n => V e.1 e.2) (environmentFilter P) (𝓝 0) := by
    apply (environment_limit_iff P _ _).mpr
    intro ε ep
    simpa only [sub_zero] using conditional_center_cancellation P V
      (fun n => ((km n).sub_const _).div_const _) law hm γ nonzero conditional joint ε ep
  let err (n : ℕ) := ((⌊C n+x*w n⌋₊:ℕ)-(C n+x*w n))/w n
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp wide
  have roundoff : Tendsto err atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ inv
    filter_upwards [feasible,wide.eventually_gt_atTop 0] with n hn wp
    have le := Nat.floor_le hn
    have strict := Nat.lt_floor_add_one (C n+x*w n)
    rw [Real.norm_eq_abs,show err n=(((⌊C n+x*w n⌋₊:ℕ):ℝ)-(C n+x*w n))/w n from rfl,
      abs_div,abs_of_pos wp,abs_of_nonpos (sub_nonpos.mpr le)]
    change _≤(w n)⁻¹
    rw [←one_div]
    exact div_le_div_of_nonneg_right (by linarith only [strict]) wp.le
  have lim := ((tendsto_const_nhds (x:=x)).add (roundoff.comp (environment_index_tendsto P))).sub zero
  rw [add_zero,sub_zero] at lim
  apply lim.congr'
  filter_upwards [(environment_index_tendsto P).eventually (wide.eventually_gt_atTop 0)] with e wp
  dsimp only [Function.comp_apply,err,V]
  field_simp; ring
end GTAll.Quenched
