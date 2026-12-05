import GTAll.QuenchedBoundedEnvironmentMean
import GTAll.QuenchedPhaseL2ToConditionalTests
import Mathlib.Probability.Kernel.MeasurableIntegral
namespace GTAll.Quenched
open Filter Topology Set Real MeasureTheory ProbabilityTheory GTAll.GaussianLimit
open scoped BoundedContinuousFunction

private theorem integrable_bounded_nonnegative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} {B : ℝ} (mg : Measurable g) (range : ∀ x,g x∈Icc 0 B) :
    Integrable g P := (integrable_const B).mono' mg.aestronglyMeasurable
      (.of_forall fun x => (norm_of_nonneg (range x).1).le.trans (range x).2)

/-- Mean convergence for continuous bounded tests of a shared-data seed
kernel from conditional phase convergence and only annealed tightness.
No uniform tail bound at every fixed shared graph or clock is required. -/
theorem shared_continuous_tests_of_annealed_tightness {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (K : ∀ n,Kernel (E n) ℝ)
    [∀ n,IsMarkovKernel (K n)] (normal : ProbabilityMeasure ℝ)
    (chars : ∀ t : ℝ,Tendsto (fun i : Σ n,E n => charFun (K i.1 i.2) t)
      (environmentFilter P) (𝓝 (charFun (normal : Measure ℝ) t)))
    (tight : ∀ δ : ℝ,0<δ → ∃ R>0,(normal : Measure ℝ).real {x | R < |x|}≤δ ∧
      ∀ᶠ n in atTop,(∫ e,(K n e).real {x | R < |x|} ∂P n)≤δ)
    (f : ℝ →ᵇ ℂ) :
    Tendsto (fun n => ∫ e,dist (∫ x,f x ∂K n e) (∫ x,f x ∂(normal : Measure ℝ)) ∂P n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(8*(1+‖f‖))
  have dp : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨R,rp,small,seq⟩ := tight δ dp
  letI : Fact (0<4*R) := ⟨by positivity⟩
  obtain ⟨g,bound,agree⟩ := periodic_extension rp f
  let ν := (normal : Measure ℝ)
  let mid (i : Σ n,E n) := dist (periodicAverage (K i.1 i.2) g) (periodicAverage ν g)
  have mid0 : Tendsto mid (environmentFilter P) (𝓝 0) := by
    simpa only [mid,dist_self] using
      (filtered_periodic_test_limit (environmentFilter P) (fun i : Σ n,E n => K i.1 i.2) ν chars g).dist
        (tendsto_const_nhds (x:=periodicAverage ν g))
  have mb (n) : Measurable (fun e => mid ⟨n,e⟩) :=
    ((g.continuous.comp (AddCircle.continuous_mk' (4*R))).stronglyMeasurable.integral_kernel (κ:=K n)).measurable.dist measurable_const
  have normave (m : Measure ℝ) [IsProbabilityMeasure m] : ‖periodicAverage m g‖≤‖f‖ := by
    simpa only [periodicAverage,measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=m) (f:=fun x : ℝ => g (x : AddCircle (4*R)))
        (.of_forall fun _ => bound _)
  have range (i) : mid i∈Icc 0 (2*‖f‖) :=
    ⟨dist_nonneg,(dist_le_norm_add_norm ..).trans (by linarith only [normave (K i.1 i.2),normave ν])⟩
  have middle := bounded_environment_mean_vanishes P mid (2*‖f‖) mb range mid0
  let D := {x : ℝ | R < |x|}
  have dm : MeasurableSet D := (isOpen_lt continuous_const continuous_abs).measurableSet
  have sm (n : ℕ) : Measurable (fun e => (K n e).real D) := ((K n).measurable_coe dm).ennreal_toReal
  have intA (n : ℕ) := integrable_bounded_nonnegative (P n) (sm n) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  let L (i : Σ n,E n) := dist (∫ x,f x ∂K i.1 i.2) (∫ x,f x ∂ν)
  have normtest (m : Measure ℝ) [IsProbabilityMeasure m] : ‖∫ x,f x ∂m‖≤‖f‖ := by
    simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ:=m) (f:=fun x => f x) (.of_forall (fun x => f.norm_coe_le_norm x))
  have intL (n) : Integrable (fun e => L ⟨n,e⟩) (P n) := integrable_bounded_nonnegative (P n)
    ((f.continuous.stronglyMeasurable.integral_kernel (κ:=K n)).measurable.dist measurable_const)
    (fun e => ⟨dist_nonneg,(dist_le_norm_add_norm ..).trans (by linarith only [normtest (K n e),normtest ν] : _≤2*‖f‖)⟩)
  have width : (2*‖f‖)*δ≤ε/4 := by
    dsimp only [δ]; rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [ep.le]
  filter_upwards [seq,middle.eventually (gt_mem_nhds (half_pos ep))] with n tail near
  have im := integrable_bounded_nonnegative (P n) (mb n) (fun e => range ⟨n,e⟩)
  have est := integral_mono (intL n) (((intA n).const_mul (2*‖f‖)).add im |>.add (integrable_const ((2*‖f‖)*ν.real D)))
    (fun e => show L ⟨n,e⟩≤2*‖f‖*(K n e).real D+mid ⟨n,e⟩+2*‖f‖*ν.real D by
      have a := periodic_integral_tail (K n e) f g bound agree
      have b := periodic_integral_tail ν f g bound agree
      rw [dist_comm] at b
      exact (dist_triangle _ (periodicAverage (K n e) g) _).trans
        ((add_le_add a ((dist_triangle _ (periodicAverage ν g) _).trans (add_le_add_left b _))).trans_eq (by ring)))
  change (∫ e,L ⟨n,e⟩ ∂P n)≤∫ e,2*‖f‖*(K n e).real D+mid ⟨n,e⟩+2*‖f‖*ν.real D ∂P n at est
  have iterm : Integrable (fun e => 2*‖f‖*(K n e).real D) (P n) := (intA n).const_mul _
  have ipair : Integrable (fun e => 2*‖f‖*(K n e).real D+mid ⟨n,e⟩) (P n) := iterm.add im
  rw [integral_add ipair (integrable_const (2*‖f‖*ν.real D)),integral_add iterm im,
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at est
  change dist (∫ e,L ⟨n,e⟩ ∂P n) 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => dist_nonneg)]
  have left := (mul_le_mul_of_nonneg_left tail (by positivity : 0≤2*‖f‖)).trans width
  have right := (mul_le_mul_of_nonneg_left small (by positivity : 0≤2*‖f‖)).trans width
  change 2*‖f‖*(∫ e,(K n e).real D ∂P n)≤ε/4 at left
  change 2*‖f‖*ν.real D≤ε/4 at right
  linarith only [left,right,near,est]
end GTAll.Quenched
