import GTAll.QuenchedKernelEventLimits
import GTAll.QuenchedGaussianFrequencyTails
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Filter Topology Set GTAll.GaussianLimit

/-- The annealed tightness used for Fourier inversion follows from the same
conditional characteristics, even if the shared observation has no atoms. -/
theorem shared_kernel_tightness_of_phases {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (K : ∀ n,Kernel (E n) ℝ)
    [∀ n,IsMarkovKernel (K n)] (ν : ProbabilityMeasure ℝ)
    (chars : ∀ t : ℝ,Tendsto (fun i : Σ n,E n => charFun (K i.1 i.2) t) (environmentFilter P)
      (𝓝 (charFun (ν : Measure ℝ) t))) :
    ∀ δ : ℝ,0<δ → ∃ R>0,(ν : Measure ℝ).real {x | R < |x|}≤δ ∧
      ∀ᶠ n in atTop,(∫ e,(K n e).real {x | R < |x|} ∂P n)≤δ := by
  let M (n : ℕ) := K n ∘ₘ P n
  have annealed (t : ℝ) : Tendsto (fun n => charFun (M n) t) atTop (𝓝 (charFun (ν : Measure ℝ) t)) := by
    let f (x : ℝ) := Complex.exp ((t:ℂ)*x*Complex.I)
    let g (i : Σ n,E n) := charFun (K i.1 i.2) t
    let a := charFun (ν : Measure ℝ) t
    have fc : Continuous f := by dsimp only [f]; fun_prop
    have id (n) : charFun (M n) t=∫ e,g ⟨n,e⟩ ∂P n := by
      have int : Integrable f (M n) := (integrable_const (1:ℝ)).mono' fc.aestronglyMeasurable
        (.of_forall fun x => by simp [f,Complex.norm_exp])
      simp only [g,charFun_apply_real]
      change (∫ x,f x ∂(K n ∘ₘ P n))=∫ e,∫ x,f x ∂K n e ∂P n
      change Integrable f (K n ∘ₘ P n) at int
      rw [Measure.comp_eq_comp_const_apply] at int ⊢
      exact Kernel.integral_comp int
    have mg (n) : Measurable (fun e => g ⟨n,e⟩) := by
      simp only [g,charFun_apply_real]
      exact (fc.stronglyMeasurable.integral_kernel (κ:=K n)).measurable
    have price := bounded_environment_mean_vanishes P (fun i => ‖g i-a‖) 2
      (fun n => ((mg n).sub_const a).norm) (fun i => ⟨norm_nonneg _,(norm_sub_le (g i) a).trans
        (by dsimp only [g,a]; linarith only [norm_charFun_le_one (μ:=K i.1 i.2) t,norm_charFun_le_one (μ:=(ν : Measure ℝ)) t])⟩)
      (by simpa only [g,a,sub_self,norm_zero] using ((chars t).sub_const (charFun (ν : Measure ℝ) t)).norm)
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [price.eventually (gt_mem_nhds ep)] with n good
    have gi : Integrable (fun e => g ⟨n,e⟩) (P n) := (integrable_const (1:ℝ)).mono' (mg n).aestronglyMeasurable
      (.of_forall fun e => norm_charFun_le_one (μ:=K n e) t)
    have sub : (∫ e,g ⟨n,e⟩-a ∂P n)=(∫ e,g ⟨n,e⟩ ∂P n)-a := by
      rw [integral_sub gi (integrable_const _)]; simp
    rw [dist_eq_norm,id,←sub]
    exact (norm_integral_le_integral_norm _).trans_lt good
  intro δ dp
  obtain ⟨R,rp,base,small⟩ := tight_from_probability_characteristics M (ν : Measure ℝ) annealed δ dp
  refine ⟨R,rp,base,?_⟩
  let A := {x : ℝ | R < |x|}
  have am : MeasurableSet A := (isOpen_lt continuous_const continuous_abs).measurableSet
  filter_upwards [small] with n h
  let one := A.indicator (fun _ => (1:ℝ))
  have int : Integrable one (K n ∘ₘ P n) := (integrable_const _).indicator am
  have mix : (∫ x,one x ∂(K n ∘ₘ P n))=∫ e,∫ x,one x ∂K n e ∂P n := by
    rw [Measure.comp_eq_comp_const_apply] at int ⊢
    exact Kernel.integral_comp int
  have outer : (∫ x,one x ∂(K n ∘ₘ P n))=(M n).real A := integral_indicator_one am
  have inner (e : E n) : (∫ x,one x ∂K n e)=(K n e).real A := integral_indicator_one am
  simp only [inner,outer] at mix
  exact mix.ge.trans h

/-- Continuity-set probabilities of the exact private seed kernel
concentrate in mean square from the conditional characteristic functions
alone. Shared numerical clocks are included in the base space. -/
theorem shared_event_l2_from_conditional_phases {E : ℕ → Type*} [∀ n,MeasurableSpace (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)] (K : ∀ n,Kernel (E n) ℝ)
    [∀ n,IsMarkovKernel (K n)] (ν : ProbabilityMeasure ℝ)
    (chars : ∀ t : ℝ,Tendsto (fun i : Σ n,E n => charFun (K i.1 i.2) t) (environmentFilter P)
      (𝓝 (charFun (ν : Measure ℝ) t)))
    (A : Set ℝ) (ma : MeasurableSet A) (bd : (ν : Measure ℝ) (frontier A)=0) :
    Tendsto (fun n => ∫ e,((K n e).real A-(ν : Measure ℝ).real A)^2 ∂P n) atTop (𝓝 0) :=
  shared_kernel_event_mean_square P K ν (shared_kernel_weak_of_phase_and_annealed_tightness P K ν chars
    (shared_kernel_tightness_of_phases P K ν chars)) A ma bd
end GTAll.Quenched
