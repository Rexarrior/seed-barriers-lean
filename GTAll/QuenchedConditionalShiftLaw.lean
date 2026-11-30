import GTAll.ConditionalCenterCancellation
import GTAll.QuenchedCDFFourierLimit
import GTAll.ReferenceEnvironmentFilter
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
namespace GTAll.Quenched
open Set MeasureTheory ProbabilityTheory Topology Filter GTAll.GaussianLimit GTAll.Energy
open scoped ProbabilityTheory

/-- Factor the phase of a sum on the original sample by disintegration
at the observation. The centered conditional kernel is built from the
same joint sample, including on every observation of positive mass. -/
theorem observed_shift_phase {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (U : Ω → ℝ) (V : E → ℝ)
    (xm : Measurable X) (um : Measurable U) (vm : Measurable V) (t : ℝ) :
    charFun (P.map (fun ω => V (X ω)+U ω)) t=
      ∫ x,Complex.exp (((t*V x:ℝ):ℂ)*Complex.I)*charFun (condDistrib U X P x) t ∂P.map X := by
  let F (z : E × ℝ) := unitPhase t 1 (V z.1+z.2)
  have fm : Measurable F := by dsimp only [F,unitPhase]; fun_prop
  have iF : Integrable F ((P.map X) ⊗ₘ condDistrib U X P) := by
    letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map xm.aemeasurable
    apply (integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable
    exact .of_forall (fun z => by simp [F,unitPhase,Complex.norm_exp])
  have same := compProd_map_condDistrib (mβ:=inferInstanceAs (MeasurableSpace E)) (X:=X) (μ:=P) um.aemeasurable
  have h := Measure.integral_compProd iF
  rw [same,integral_map (xm.prodMk um).aemeasurable fm.aestronglyMeasurable] at h
  have φm : Measurable (unitPhase t 1) := by
    change Measurable (fun u : ℝ => Complex.exp (((t*u/1:ℝ):ℂ)*Complex.I))
    fun_prop
  have cf (μ : Measure ℝ) : charFun μ t=∫ u,unitPhase t 1 u ∂μ := by
    simp only [charFun_apply_real,unitPhase,div_one,Complex.ofReal_mul]
  have sumM : Measurable (fun ω => V (X ω)+U ω) := (vm.comp xm).add um
  rw [cf,integral_map sumM.aemeasurable φm.aestronglyMeasurable]
  apply h.trans
  apply integral_congr_ae
  refine .of_forall (fun x => ?_)
  change (∫ u,F (x,u) ∂condDistrib U X P x)=_ * charFun (condDistrib U X P x) t
  rw [cf,←integral_const_mul]
  apply integral_congr_ae
  refine .of_forall (fun u => ?_)
  dsimp only [F,unitPhase]
  rw [div_one,div_one,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- Conditional cut probabilities on varying, countable environments yield
L¹ convergence of the same conditional phases. The only tail estimates
needed come from the fixed limiting probability law. -/
theorem conditional_phase_from_physical_cuts {E : ℕ → Type*} [∀ n,Countable (E n)] [∀ n,MeasurableSpace (E n)]
    [∀ n,MeasurableSingletonClass (E n)] (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)]
    (K : ∀ n,E n → Measure ℝ) [∀ n e,IsProbabilityMeasure (K n e)] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (cdf : ∀ x : ℝ,Tendsto (fun i : Sigma E => (K i.1 i.2).real (Iic x)) (environmentFilter P) (𝓝 (Q.real (Iic x))))
    (t : ℝ) : Tendsto (fun n => ∫ e,‖charFun (K n e) t-charFun Q t‖ ∂P n) atTop (𝓝 0) := by
  let Y (i : Sigma E) := ‖charFun (K i.1 i.2) t-charFun Q t‖
  have limit := phase_limit_of_all_cuts (environmentFilter P) (fun i : Sigma E => K i.1 i.2) Q cdf t
  have zn : Tendsto Y (environmentFilter P) (𝓝 0) := by simpa only [Y,sub_self,norm_zero] using (limit.sub_const (charFun Q t)).norm
  have cap (i : Sigma E) : Y i≤2 := (norm_sub_le _ _).trans ((add_le_add (norm_charFun_le_one _) (norm_charFun_le_one _)).trans_eq (by norm_num))
  apply tendsto_order.mpr
  constructor
  · intro b hb; exact .of_forall (fun n => hb.trans_le (integral_nonneg (fun _ => norm_nonneg _)))
  · intro b bp
    have small := (environment_limit_iff P Y 0).mp zn (b/2) (half_pos bp)
    have pr := (tendsto_const_nhds (x:=b/2)).add (small.mul_const 2)
    rw [zero_mul,add_zero] at pr
    filter_upwards [pr.eventually (gt_mem_nhds (half_lt_self bp))] with n pay
    let S := {e : E n | b/2≤|Y ⟨n,e⟩-0|}
    have sm : MeasurableSet S := S.to_countable.measurableSet
    have si := (integrable_const (μ:=P n) (2:ℝ)).indicator sm
    have yi : Integrable (fun e : E n => Y ⟨n,e⟩) (P n) := (integrable_const (2:ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable (.of_forall (fun e => by
        rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact cap _))
    have paid := integral_mono yi ((integrable_const (b/2)).add si) (fun e => show Y ⟨n,e⟩≤b/2+S.indicator (fun _ => 2) e by
      by_cases h : e∈S
      · rw [indicator_of_mem h]; linarith only [cap ⟨n,e⟩,bp]
      · rw [indicator_of_not_mem h,add_zero]
        change ¬b/2≤|Y ⟨n,e⟩-0| at h
        exact (le_abs_self (Y ⟨n,e⟩)).trans (by simpa only [sub_zero] using (lt_of_not_ge h).le))
    change (∫ e,Y ⟨n,e⟩ ∂P n)≤∫ e,b/2+S.indicator (fun _ => 2) e ∂P n at paid
    rw [integral_add (integrable_const _) si,integral_const,integral_indicator sm,setIntegral_const] at paid
    simpa only [measureReal_univ_eq_one,one_smul,smul_eq_mul] using paid.trans_lt (by
      simpa only [measureReal_univ_eq_one,one_smul,smul_eq_mul,one_mul,S] using pay)
end GTAll.Quenched
