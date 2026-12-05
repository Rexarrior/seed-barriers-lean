import GTAll.ReferenceOriginalWordWeak
import GTAll.ReferenceAverageOrder

namespace GTAll.Quenched
open MeasureTheory Filter Topology ProbabilityTheory Set

/-- Weak convergence in probability of conditional laws implies mean-square
convergence of each conditional characteristic function. Environments live
on different spaces for different n; the proof integrates their exact laws. -/
theorem conditional_reference_characteristic_l2 {E : ℕ → Type*} [∀ n,Countable (E n)]
    [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSingletonClass (E n)]
    (P : ∀ n,Measure (E n)) [∀ n,IsProbabilityMeasure (P n)]
    (law : ((n : ℕ) × E n) → ProbabilityMeasure ℝ) (normal : ProbabilityMeasure ℝ)
    (lim : Tendsto law (environmentFilter P) (𝓝 normal)) (t : ℝ) :
    Tendsto (fun n => ∫ e,‖charFun (law ⟨n,e⟩ : Measure ℝ) t-charFun (normal : Measure ℝ) t‖^2 ∂P n)
      atTop (𝓝 0) := by
  let Y (i : (n : ℕ) × E n) := ‖charFun (law i : Measure ℝ) t-charFun (normal : Measure ℝ) t‖^2
  have chars : Tendsto (fun i => charFun (law i : Measure ℝ) t) (environmentFilter P) (𝓝 (charFun (normal : Measure ℝ) t)) := by
    simp only [charFun_eq_integral_innerProbChar]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp lim _
  have zero : Tendsto Y (environmentFilter P) (𝓝 0) := by
    simpa only [Y,sub_self,norm_zero,zero_pow (by decide : 2≠0)] using (chars.sub_const (charFun (normal : Measure ℝ) t)).norm.pow 2
  have yn (i) : 0≤Y i := sq_nonneg _
  have cap (i) : Y i≤4 := by
    letI : IsProbabilityMeasure (law i : Measure ℝ) := (law i).prop
    letI : IsProbabilityMeasure (normal : Measure ℝ) := normal.prop
    have b := (norm_sub_le _ _).trans (add_le_add (norm_charFun_le_one (μ:=(law i : Measure ℝ)) t) (norm_charFun_le_one (μ:=(normal : Measure ℝ)) t))
    exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans_eq (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro a an; exact .of_forall (fun n => an.trans_le (integral_nonneg (fun e => yn ⟨n,e⟩)))
  · intro b bp
    let ε := b/2
    have ep : 0<ε := half_pos bp
    have half : ε<b := half_lt_self bp
    have tail := (environment_limit_iff P Y 0).mp zero ε ep
    have price := tendsto_const_nhds (x:=ε) |>.add (tail.mul_const 4)
    rw [zero_mul,add_zero] at price
    filter_upwards [price.eventually (gt_mem_nhds half)] with n small
    let B := {e : E n | ε≤|Y ⟨n,e⟩-0|}
    have mb : MeasurableSet B := B.to_countable.measurableSet
    have ib := (integrable_const (μ:=P n) (4:ℝ)).indicator mb
    have yi : Integrable (fun e : E n => Y ⟨n,e⟩) (P n) := (integrable_const (4:ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable (.of_forall fun e => by
        rw [Real.norm_eq_abs,abs_of_nonneg (yn _)]; exact cap _)
    have h := integral_mono yi ((integrable_const ε).add ib) (fun e => show Y ⟨n,e⟩≤ε+B.indicator (fun _ => 4) e by
      by_cases mem : e∈B
      · rw [indicator_of_mem mem]; linarith only [cap ⟨n,e⟩,ep]
      · rw [indicator_of_not_mem mem,add_zero]
        change ¬ε≤|Y ⟨n,e⟩-0| at mem
        simpa only [sub_zero,abs_of_nonneg (yn _)] using (lt_of_not_ge mem).le)
    change (∫ e,Y ⟨n,e⟩ ∂P n)≤∫ e,ε+B.indicator (fun _ => 4) e ∂P n at h
    rw [integral_add (integrable_const _) ib,integral_const,integral_indicator mb,setIntegral_const] at h
    simpa only [measureReal_univ_eq_one,one_smul,smul_eq_mul,one_mul] using h.trans_lt (by
      simpa only [measureReal_univ_eq_one,one_smul,smul_eq_mul,one_mul,B] using small)
end GTAll.Quenched
