import GTAll.ConditionalGaussianSmoothing

namespace GTAll.GaussianLimit
open MeasureTheory Filter Topology

/-- The centered law at fixed environment may depend on the environment
in an arbitrary way. Its L¹ error controls the error in cancelling the
environmental phase, whose pointwise norm is exactly one. -/
theorem conditional_phase_factor_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → ℝ) (hv : Measurable V)
    (K : Ω → Measure ℝ) [∀ h,IsProbabilityMeasure (K h)] (t : ℝ) (γ : ℂ)
    (hk : Measurable (fun h => charFun (K h) t)) :
    ‖(∫ h,Complex.exp ((((t*V h:ℝ):ℂ))*Complex.I)*charFun (K h) t ∂P) -
      γ*charFun (P.map V) t‖ ≤ ∫ h,‖charFun (K h) t-γ‖ ∂P := by
  let φ (h : Ω) := Complex.exp (((t*V h:ℝ):ℂ)*Complex.I)
  have norm (h : Ω) : ‖φ h‖=1 := Complex.norm_exp_ofReal_mul_I _
  have measured : Measurable φ := by
    dsimp only [φ]; exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hv)).mul measurable_const)
  have ip : Integrable φ P := (integrable_const (1:ℝ)).mono' measured.aestronglyMeasurable
    (.of_forall fun h => (norm h).le)
  have ic : Integrable (fun h => φ h*charFun (K h) t) P :=
    (integrable_const (1:ℝ)).mono' (measured.mul hk).aestronglyMeasurable
      (.of_forall fun h => by rw [norm_mul,norm,one_mul]; exact norm_charFun_le_one _)
  have cf : charFun (P.map V) t=∫ h,φ h ∂P := by
    rw [charFun_apply_real,integral_map hv.aemeasurable
      (show Continuous (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) from Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable]
    simp only [φ,Complex.ofReal_mul]
  rw [cf,←integral_const_mul,←integral_sub ic (ip.const_mul γ)]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  refine .of_forall (fun h => ?_)
  change ‖φ h*charFun (K h) t-γ*φ h‖=‖charFun (K h) t-γ‖
  rw [show φ h*charFun (K h) t-γ*φ h=φ h*(charFun (K h) t-γ) by ring,norm_mul,norm,one_mul]

/-- If the centered conditional transform and the total transform have
the same nonvanishing limit, the environmental shift vanishes in
probability. The environment spaces may vary with n. -/
theorem conditional_center_cancellation {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)]
    (V : ∀ n,Ω n → ℝ) (hv : ∀ n,Measurable (V n))
    (K : ∀ n,Ω n → Measure ℝ) [∀ n h,IsProbabilityMeasure (K n h)]
    (hk : ∀ n t,Measurable (fun h => charFun (K n h) t)) (γ : ℝ → ℂ) (nz : ∀ t,γ t≠0)
    (conditional : ∀ t,Tendsto (fun n => ∫ h,‖charFun (K n h) t-γ t‖ ∂(P n)) atTop (𝓝 0))
    (total : ∀ t,Tendsto (fun n => ∫ h,Complex.exp (((t*V n h:ℝ):ℂ)*Complex.I)*charFun (K n h) t ∂(P n)) atTop (𝓝 (γ t)))
    (ε : ℝ) (ep : 0<ε) : Tendsto (fun n => (P n).real {h | ε≤|V n h|}) atTop (𝓝 0) := by
  let D n := (P n).map (V n)
  letI (n : ℕ) : IsProbabilityMeasure (D n) := isProbabilityMeasure_map (hv n).aemeasurable
  have ct (t : ℝ) : Tendsto (fun n => charFun (D n) t) atTop (𝓝 1) := by
    let T n := ∫ h,Complex.exp (((t*V n h:ℝ):ℂ)*Complex.I)*charFun (K n h) t ∂(P n)
    have error : Tendsto (fun n => T n-γ t*charFun (D n) t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
        conditional_phase_factor_error (P n) (V n) (hv n) (K n) t (γ t) (hk n t)) (conditional t)
    have lim : Tendsto (fun n => γ t*charFun (D n) t) atTop (𝓝 (γ t)) := by
      simpa only [sub_zero,sub_sub_cancel,T] using (total t).sub error
    have cancel := lim.div_const (γ t)
    simpa only [mul_div_cancel_left₀ _ (nz t),div_self (nz t)] using cancel
  refine (zero_displacement_of_characteristics D ct ε ep).congr' ?_
  refine .of_forall (fun n => ?_)
  exact map_measureReal_apply (hv n) (isClosed_le continuous_const continuous_abs).measurableSet

end GTAll.GaussianLimit
