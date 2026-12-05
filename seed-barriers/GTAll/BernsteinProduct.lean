import GTAll.BernsteinScalar
import GTAll.ClockMean
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Basic

namespace GTAll.Concentration

open MeasureTheory ProbabilityTheory Finset Set

/-- For one bounded, centered summand the MGF pays its actual variance
    and the manuscript's exact bounded-increment correction. -/
theorem row_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (mx : Measurable X) (B : ℝ) (rangeX : ∀ x,|X x|≤B)
    (centered : ∫ x,X x ∂P=0) {t : ℝ} (ht : 0≤t) (small : t*B<3) :
    mgf X P t≤Real.exp (t^2/(2*(1-t*B/3))*variance X P) := by
  let c := t^2/(2*(1-t*B/3))
  have lp : MemLp X 2 P := MemLp.of_bound (p:=2) mx.aestronglyMeasurable B
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using rangeX x))
  have ix := lp.integrable one_le_two
  have up (x : Ω) : t*X x≤t*B := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (rangeX x)) ht
  have ie : Integrable (fun x => Real.exp (t*X x)) P :=
    (integrable_const (μ:=P) (Real.exp (t*B))).mono' ((measurable_const.mul mx).exp.aestronglyMeasurable) (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (up x)))
  have f (x : Ω) : Real.exp (t*X x)≤1+t*X x+c*(X x)^2 := by
    convert exponential_remainder _ _ (up x) small using 1; dsimp [c]; ring
  have i₁ : Integrable (fun x => 1+t*X x) P := (integrable_const _).add (ix.const_mul t)
  have i₂ : Integrable (fun x => c*(X x)^2) P := lp.integrable_sq.const_mul c
  have b := integral_mono ie (i₁.add i₂) f
  change (∫ x,Real.exp (t*X x) ∂P)≤∫ x,1+t*X x+c*(X x)^2 ∂P at b
  rw [integral_add i₁ i₂,integral_add (integrable_const _) (ix.const_mul t),
    integral_const_mul,integral_const_mul,centered,integral_const,measureReal_univ_eq_one,one_smul,mul_zero,add_zero] at b
  have var : variance X P=∫ x,(X x)^2 ∂P := by simp [variance_def' lp,centered]
  apply b.trans
  rw [←var,add_comm]
  exact Real.add_one_le_exp _

/-- One-sided Bernstein inequality for independent (possibly heterogeneous)
    rows. The given variance budget is a bound on the sum of actual variances. -/
theorem product_bernstein {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i,MeasurableSpace (Ω i)]
    (P : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)] (X : ∀ i,Ω i → ℝ)
    (mx : ∀ i,Measurable (X i)) {B V e : ℝ} (b0 : 0≤B) (v0 : 0<V) (e0 : 0<e)
    (bounded : ∀ i x,|X i x|≤B) (centered : ∀ i,∫ x,X i x ∂P i=0)
    (budget : ∑ i,variance (X i) (P i)≤V) :
    (Measure.pi P).real {w | e≤∑ i,X i (w i)}≤Real.exp (-(e^2)/(2*(V+B*e/3))) := by
  classical
  let τ := e/(V+B*e/3)
  let c := τ^2/(2*(1-τ*B/3))
  have den : 0<V+B*e/3 := by positivity
  have tpos : 0<τ := div_pos e0 den
  have id : τ*(V+B*e/3)=e := div_mul_cancel₀ _ den.ne'
  have small : τ*B<3 := by
    dsimp [τ]; rw [div_mul_eq_mul_div,(div_lt_iff₀ den)]; linarith
  have cpos : 0≤c := div_nonneg (sq_nonneg _) (by linarith)
  let Y := fun w : ∀ i,Ω i => ∑ i,X i (w i)
  have mY : Measurable Y := Finset.measurable_sum _ (fun i _ => (mx i).comp (measurable_pi_apply i))
  have maxY (w : ∀ i,Ω i) : Y w≤Fintype.card I*B := by
    calc _≤∑ _i : I,B := sum_le_sum (fun i _ => (le_abs_self _).trans (bounded i (w i)))
         _=_ := by simp
  have ix : Integrable (fun w => Real.exp (τ*Y w)) (Measure.pi P) :=
    (integrable_const (μ:=Measure.pi P) (Real.exp (τ*(Fintype.card I*B)))).mono' ((measurable_const.mul mY).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun w => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (maxY _) tpos.le)))
  have fact : mgf Y (Measure.pi P) τ=∏ i,mgf (X i) (P i) τ := by
    letI (i : I) : MeasureSpace (Ω i) := ⟨P i⟩
    unfold mgf
    change (∫ w,Real.exp (τ*∑ i,X i (w i)) ∂Measure.pi P)=_
    simp_rw [mul_sum,Real.exp_sum]
    letI (i : I) : SigmaFinite (volume : Measure (Ω i)) := by change SigmaFinite (P i); infer_instance
    simpa only [volume_pi] using (integral_fintype_prod_eq_prod I (fun i x => Real.exp (τ*X i x)))
  have bound : mgf Y (Measure.pi P) τ≤Real.exp (c*V) := by
    rw [fact]; apply le_trans (Finset.prod_le_prod (fun i _ => integral_nonneg (fun x => (Real.exp_pos _).le))
      (fun i _ => row_mgf (P i) (X i) (mx i) B (bounded i) (centered i) tpos.le small))
    rw [←Real.exp_sum,←mul_sum]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left budget cpos)
  have out := measure_ge_le_exp_mul_mgf e tpos.le ix
  apply out.trans ((mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans ?_)
  rw [←Real.exp_add]; apply Real.exp_le_exp.mpr
  have relation : (1-τ*B/3)*e=τ*V := by linarith [id]
  have denom2 : 0<2*(1-τ*B/3) := by linarith
  have mid : c*V=τ*e/2 := by
    dsimp only [c]; rw [div_mul_eq_mul_div]
    apply (div_eq_iff denom2.ne').mpr
    have mult := congrArg (fun z : ℝ => τ*z) relation
    dsimp only at mult; nlinarith
  rw [mid]
  apply le_of_eq
  dsimp [τ]; field_simp; ring

end GTAll.Concentration
