import GTAll.FirstHitExponentialSubmartingale
import GTAll.BernsteinProduct
import GTAll.TiltBoundary
namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Set Finset Filter Topology Real GTAll.Concentration
open Classical

theorem original_independent_martingale_crossing {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i,MeasurableSpace (Ω i)] (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)]
    (F : Filtration NNReal (MeasurableSpace.pi : MeasurableSpace (∀ i,Ω i)))
    (X : ∀ i,NNReal → Ω i → ℝ) (meas : ∀ i t,Measurable (X i t)) (r : NNReal)
    {b v a : ℝ} (bp : 0<b) (vp : 0<v) (ap : 0<a)
    (bound : ∀ t,∃ c : ℝ,∀ i z,|X i t z|≤c) (jump : ∀ i z,|X i r z|≤b)
    (center : ∀ i,∫ z,X i r z ∂μ i=0) (varianceBound : ∑ i,variance (X i r) (μ i)≤v)
    (mart : Martingale (fun t w => ∑ i,X i t (w i)) F (Measure.pi μ))
    (rc : ∀ᵐ w ∂Measure.pi μ,∀ t : NNReal,ContinuousWithinAt (fun t => ∑ i,X i t (w i)) (Ici t) t) :
    (Measure.pi μ).real {w | ∃ t≤r,a<∑ i,X i t (w i)}≤exp (-a^2/(2*(v+b*a/3))) := by
  let P := Measure.pi μ
  let θ := a/(v+b*a/3)
  obtain ⟨θp,small,opt⟩ := optimized_tilt vp bp ap
  change 0<θ at θp
  change θ*b<3 at small
  let Y := fun (t : NNReal) (w : ∀ i,Ω i) => ∑ i,X i t (w i)
  let Z := fun (t : NNReal) w => exp (θ*Y t w)
  have scaled : Martingale (fun t w => θ*Y t w) F P := mart.smul θ
  have cap (t) : ∃ d : ℝ,∀ w,|θ*Y t w|≤d := by
    obtain ⟨c,bc⟩ := bound t
    refine ⟨θ*(Fintype.card ι*c),fun w => ?_⟩
    rw [abs_mul,abs_of_pos θp]
    apply mul_le_mul_of_nonneg_left _ θp.le
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bc i (w i)).trans_eq (by simp))
  have sub : Submartingale Z F P := bounded_date_exponential_submartingale P F _ scaled cap
  have maxI := calendar_submartingale_ville P F Z sub (fun _ _ => (exp_pos _).le) r (a:=exp (θ*a)) (exp_pos _)
    (rc.mono fun w hw t => continuous_exp.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul (hw t)))
  have inside : {w | ∃ t≤r,a<Y t w}⊆{w | ∃ t≤r,exp (θ*a)<Z t w} :=
    fun w ⟨t,tr,hit⟩ => ⟨t,tr,exp_lt_exp.mpr (mul_lt_mul_of_pos_left hit θp)⟩
  let c := θ^2/(2*(1-θ*b/3))
  have cn : 0≤c := div_nonneg (sq_nonneg _) (by linarith only [small])
  have fact : (∫ w,Z r w ∂P)=∏ i,mgf (X i r) (μ i) θ := by
    letI (i : ι) : MeasureSpace (Ω i) := ⟨μ i⟩
    letI (i : ι) : SigmaFinite (volume : Measure (Ω i)) := by change SigmaFinite (μ i);infer_instance
    dsimp only [Z,Y,P,mgf]
    simp_rw [mul_sum,Real.exp_sum]
    simpa only [volume_pi] using (integral_fintype_prod_eq_prod ι (fun i z => exp (θ*X i r z)))
  have endpoint : (∫ w,Z r w ∂P)≤exp (c*v) := by
    rw [fact]
    apply (prod_le_prod (fun i _ => integral_nonneg fun _ => (exp_pos _).le) (fun i _ => row_mgf (μ i) (X i r) (meas i r) b (jump i) (center i) θp.le small)).trans
    rw [←Real.exp_sum,←mul_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left varianceBound cn)
  apply (measureReal_mono (μ:=P) inside).trans (maxI.trans ((div_le_div_of_nonneg_right endpoint (exp_pos _).le).trans_eq ?_))
  rw [←exp_sub]
  congr 1
  change c*v-θ*a=_
  change -θ*a+θ^2*v/(2*(1-θ*b/3))=_ at opt
  dsimp only [c];linarith only [opt,show θ^2/(2*(1-θ*b/3))*v=θ^2*v/(2*(1-θ*b/3)) by ring]

theorem original_two_sided_independent_martingale_crossing {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i,MeasurableSpace (Ω i)] (μ : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (μ i)]
    (F : Filtration NNReal (MeasurableSpace.pi : MeasurableSpace (∀ i,Ω i)))
    (X : ∀ i,NNReal → Ω i → ℝ) (meas : ∀ i t,Measurable (X i t)) (r : NNReal)
    {b v a : ℝ} (bp : 0<b) (vp : 0<v) (ap : 0<a)
    (bound : ∀ t,∃ c : ℝ,∀ i z,|X i t z|≤c) (jump : ∀ i z,|X i r z|≤b)
    (center : ∀ i,∫ z,X i r z ∂μ i=0) (var : ∑ i,variance (X i r) (μ i)≤v)
    (mart : Martingale (fun t w => ∑ i,X i t (w i)) F (Measure.pi μ))
    (rc : ∀ᵐ w ∂Measure.pi μ,∀ t : NNReal,ContinuousWithinAt (fun t => ∑ i,X i t (w i)) (Ici t) t) :
    (Measure.pi μ).real {w | ∃ t≤r,a < |∑ i,X i t (w i)|}≤2*exp (-a^2/(2*(v+b*a/3))) := by
  let P := Measure.pi μ
  let E := fun sign : ℝ => {w : ∀ i,Ω i | ∃ t≤r,a<sign*(∑ i,X i t (w i))}
  have pos := original_independent_martingale_crossing μ F X meas r bp vp ap bound jump center var mart rc
  have nvar i : variance (fun z => -X i r z) (μ i)=variance (X i r) (μ i) := by
    rw [variance_of_integral_eq_zero (meas i r).neg.aemeasurable (by rw [integral_neg,center,neg_zero]),
      variance_of_integral_eq_zero (meas i r).aemeasurable (center i)]
    simp
  have neg := original_independent_martingale_crossing μ F (fun i t z => -X i t z) (fun i t => (meas i t).neg) r bp vp ap
    (by simpa only [abs_neg] using bound) (by simpa only [abs_neg] using jump)
    (by simpa only [integral_neg,neg_eq_zero] using center) (by simpa only [nvar] using var)
    (by simpa only [sum_neg_distrib,Pi.neg_apply] using mart.neg)
    (by simpa only [sum_neg_distrib] using rc.mono (fun w hw t => (hw t).neg))
  have cover : {w : ∀ i,Ω i | ∃ t≤r,a < |∑ i,X i t (w i)|}⊆E 1∪E (-1) := by
    rintro w ⟨t,tr,h⟩
    rcases lt_abs.mp h with hi|lo
    · exact Or.inl ⟨t,tr,by simpa using hi⟩
    · exact Or.inr ⟨t,tr,by simpa using lo⟩
  apply (measureReal_mono (μ:=P) cover).trans ((measureReal_union_le _ _).trans ?_)
  dsimp only [E,P]
  simp only [one_mul,neg_one_mul,sum_neg_distrib] at neg ⊢
  linarith only [pos,neg]
end GTAll.Clocks
