import GTAll.ConditionalGaussianSmoothing
import GTAll.AnnealedTightMoments

namespace GTAll.GaussianLimit
open MeasureTheory ProbabilityTheory Filter Topology Real Set

/-- At a finite radius a single Gaussian frequency test bounds the mass
outside the radius. The law may have atoms and has no moment condition. -/
theorem gaussian_frequency_tail_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) (rp : 0<R) :
    let γ := gaussianReal 0 1
    let s := 1/R
    let test := ∫ t,(charFun μ (s*t)).re ∂γ
    test=(∫ x,exp (-((s*x)^2)/2) ∂μ) ∧
      μ.real {x | R < |x|}*(1-exp (-(1:ℝ)/2))≤1-test := by
  intro γ s test
  let f (x : ℝ) := s*x
  let g (x : ℝ) := exp (-(x^2)/2)
  have fm : Measurable f := measurable_const.mul measurable_id
  have gc : Continuous g := by dsimp only [g]; fun_prop
  letI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map fm.aemeasurable
  have eq := gaussian_frequency_identity (μ.map f)
  simp only [f,charFun_map_mul] at eq
  rw [integral_map fm.aemeasurable gc.aestronglyMeasurable] at eq
  change test=∫ x,g (f x) ∂μ at eq
  refine ⟨eq,?_⟩
  rw [eq]
  let A := {x : ℝ | R < |x|}
  have am : MeasurableSet A := (isOpen_lt continuous_const continuous_abs).measurableSet
  have le_one (x : ℝ) : g x≤1 := exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
  have gi : Integrable (fun x => g (f x)) μ := (integrable_const (1:ℝ)).mono'
    (gc.measurable.comp fm).aestronglyMeasurable (.of_forall fun x =>
      (Real.norm_of_nonneg (exp_pos _).le).le.trans (le_one (f x)))
  have pt (x : ℝ) : A.indicator (fun _ => 1-exp (-(1:ℝ)/2)) x≤1-g (f x) := by
    by_cases hx : x∈A
    · rw [indicator_of_mem hx]
      have ax : 1≤|f x| := by
        change 1≤|1/R*x|
        rw [abs_mul,abs_of_pos (one_div_pos.mpr rp),one_div,mul_comm,←div_eq_mul_inv]
        exact (one_le_div rp).mpr (le_of_lt (show R < |x| from hx))
      have sq := pow_le_pow_left₀ (zero_le_one : 0≤(1:ℝ)) ax 2
      rw [one_pow,sq_abs] at sq
      exact sub_le_sub_left (exp_le_exp.mpr (by linarith only [sq])) 1
    · rw [indicator_of_not_mem hx]
      exact sub_nonneg.mpr (le_one _)
  have b := integral_mono ((integrable_const (μ:=μ) (1-exp (-(1:ℝ)/2))).indicator am) ((integrable_const 1).sub gi) pt
  change (∫ x,A.indicator (fun _ => 1-exp (-(1:ℝ)/2)) x ∂μ) ≤ ∫ x,1-g (f x) ∂μ at b
  rw [integral_indicator am,setIntegral_const,smul_eq_mul,integral_sub (integrable_const 1) gi,integral_const,measureReal_univ_eq_one,one_smul] at b
  exact b

/-- Pointwise convergence of the annealed characteristic functions to a
probability law supplies tightness for the kernel inversion argument. -/
theorem tight_from_probability_characteristics (M : ℕ → Measure ℝ) [∀ n,IsProbabilityMeasure (M n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (chars : ∀ t : ℝ,Tendsto (fun n => charFun (M n) t) atTop (𝓝 (charFun ν t))) :
    ∀ δ : ℝ,0<δ → ∃ R>0,ν.real {x | R < |x|}≤δ ∧ ∀ᶠ n in atTop,(M n).real {x | R < |x|}≤δ := by
  intro δ dp
  let γ := gaussianReal 0 1
  let C := 1-exp (-(1:ℝ)/2)
  have cp : 0<C := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  let R (j : ℕ) := (j:ℝ)+1
  let u (j : ℕ) := 1/R j
  let h (j : ℕ) (x : ℝ) := exp (-((u j*x)^2)/2)
  have rz (j) : 0<R j := by dsimp only [R]; positivity
  have uz : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have one : Tendsto (fun j => ∫ x,h j x ∂ν) atTop (𝓝 1) := by
    have cv (x : ℝ) : Tendsto (fun j => h j x) atTop (𝓝 (1:ℝ)) := by
      simpa only [h,zero_mul,zero_pow (by decide : 2≠0),neg_zero,zero_div,exp_zero] using
        continuous_exp.continuousAt.tendsto.comp (((uz.mul_const x).pow 2).neg.div_const 2)
    have lim := tendsto_integral_of_dominated_convergence (μ:=ν) (fun _ : ℝ => (1:ℝ))
      (fun j => (show Continuous (h j) by dsimp only [h]; fun_prop).aestronglyMeasurable)
      (integrable_const 1) (fun j => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (u j*x)]))
      (Eventually.of_forall cv)
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using lim
  have gap : 0<δ*C := mul_pos dp cp
  obtain ⟨j,hj⟩ := (one.eventually (lt_mem_nhds (sub_lt_self 1 gap))).exists
  let test (P : Measure ℝ) := ∫ t,(charFun P (u j*t)).re ∂γ
  have targ := gaussian_frequency_tail_bound ν (R j) (rz j)
  have tj : 1-δ*C<test ν := by rw [show test ν=(∫ x,h j x ∂ν) from targ.1]; exact hj
  have cv : Tendsto (fun n => test (M n)) atTop (𝓝 (test ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1:ℝ))
    · intro n
      exact (Complex.continuous_re.measurable.comp (measurable_charFun.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · exact integrable_const 1
    · intro n
      exact .of_forall fun t => (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)
    · exact .of_forall fun t => Complex.continuous_re.continuousAt.tendsto.comp (chars (u j*t))
  refine ⟨R j,rz j,(le_of_mul_le_mul_right ?_ cp),?_⟩
  · exact targ.2.trans (by linarith only [tj] : 1-test ν≤δ*C)
  · filter_upwards [cv.eventually (lt_mem_nhds tj)] with n hn
    apply le_of_mul_le_mul_right _ cp
    exact (gaussian_frequency_tail_bound (M n) (R j) (rz j)).2.trans (by linarith only [hn] : 1-test (M n)≤δ*C)
end GTAll.GaussianLimit
