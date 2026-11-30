import GTAll.DeadlineExponentialMoment
import GTAll.BernsteinProduct

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Real Finset

/-- Chernoff at a specified positive tilt, for arbitrary signed weights.
Each independent coordinate has the original rate-one exponential law. -/
theorem weighted_clock_chernoff {I : Type*} [Fintype I] (w : I → ℝ) {θ : ℝ}
    (pos : 0<θ) (small : ∀ i,|θ*w i|≤1/2) (e : ℝ) :
    (Measure.pi (fun _ : I => lifetime)).real {x | e≤∑ i,w i*(x i-1)}≤
      exp (-θ*e+2*θ^2*(∑ i,(w i)^2)) := by
  let P := Measure.pi (fun _ : I => lifetime)
  let F (x : I → ℝ) := ∑ i,w i*(x i-1)
  let f (i : I) (x : ℝ) := exp ((θ*w i)*(x-1))
  have eq (x : I → ℝ) : exp (θ*F x)=∏ i,f i (x i) := by
    dsimp only [F,f]; rw [mul_sum,exp_sum]; apply prod_congr rfl; intro i _; rw [mul_assoc]
  have each (i) : Integrable (f i) lifetime :=
    (centered_clock_moment (by linarith [le_abs_self (θ*w i),small i] : θ*w i<1)).1
  letI : MeasureSpace ℝ := ⟨lifetime⟩
  haveI : SigmaFinite (volume : Measure ℝ) := by change SigmaFinite lifetime; infer_instance
  have int : Integrable (fun x => exp (θ*F x)) P := by
    simp_rw [eq]
    exact Integrable.fintype_prod each
  have mom : mgf F P θ=∏ i,∫ x,f i x ∂lifetime := by
    unfold mgf; simp_rw [eq]; exact integral_fintype_prod_eq_prod I f
  have limit := prod_le_prod (s:=(univ : Finset I)) (f:=fun i => ∫ x,f i x ∂lifetime)
    (fun i _ => integral_nonneg (fun x => (exp_pos _).le)) (fun i _ => centered_clock_quadratic (small i))
  rw [←exp_sum] at limit
  have sumEq : (∑ i,2*(θ*w i)^2)=2*θ^2*(∑ i,(w i)^2) := by simp [mul_pow,mul_assoc,mul_sum]
  have mark := measure_ge_le_exp_mul_mgf (μ:=P) (X:=F) e pos.le int
  rw [mom] at mark
  exact mark.trans ((mul_le_mul_of_nonneg_left limit (exp_pos _).le).trans_eq (by rw [←exp_add,sumEq]))

/-- Two-sided nonasymptotic timing error using the maximum weight and the
square sum. The constants are absolute and independent of the history. -/
theorem weighted_clock_tail {I : Type*} [Fintype I] (w : I → ℝ) {B V e : ℝ}
    (bpos : 0<B) (vpos : 0<V) (epos : 0<e) (bd : ∀ i,|w i|≤B) (budget : (∑ i,(w i)^2)≤V) :
    (Measure.pi (fun _ : I => lifetime)).real {x | e≤|∑ i,w i*(x i-1)|}≤
      2*exp (-min (e^2/(8*V)) (e/(4*B))) := by
  let θ := min (e/(4*V)) (1/(2*B))
  have pos : 0<θ := lt_min (by positivity) (by positivity)
  have small (i) : |θ*w i|≤1/2 := by
    rw [abs_mul,abs_of_pos pos]
    have h := (le_div_iff₀ (by positivity : 0<2*B)).mp (min_le_right (e/(4*V)) (1/(2*B)))
    exact (mul_le_mul_of_nonneg_left (bd i) pos.le).trans (by dsimp only [θ]; linarith only [h])
  have pay : θ*(4*V)≤e := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have cut : θ*e/2=min (e^2/(8*V)) (e/(4*B)) := by
    rw [show θ*e/2=θ*(e/2) by ring,min_mul_of_nonneg _ _ (by positivity : 0≤e/2)]
    congr 1 <;> ring
  have bound := mul_le_mul_of_nonneg_left budget (by positivity : 0≤2*θ^2)
  have expo : -θ*e+2*θ^2*(∑ i,(w i)^2)≤-min (e^2/(8*V)) (e/(4*B)) := by
    rw [←cut]; nlinarith only [bound,mul_le_mul_of_nonneg_left pay pos.le]
  let F (x : I → ℝ) := ∑ i,w i*(x i-1)
  let P := Measure.pi (fun _ : I => lifetime)
  have plus := (weighted_clock_chernoff w pos small e).trans (exp_le_exp.mpr expo)
  have neg := weighted_clock_chernoff (fun i => -w i) pos (fun i => by simpa only [mul_neg,abs_neg] using small i) e
  simp only [neg_mul,sum_neg_distrib,even_two.neg_pow] at neg
  have sub : {x | e≤|F x|}⊆{x | e≤F x}∪{x | e≤ -F x} := by
    intro x hx; change e≤|F x| at hx; rcases le_abs.mp hx with left|right
    · exact Or.inl left
    · exact Or.inr (by change e≤ -F x; linarith)
  have all := (measureReal_mono (μ:=P) sub).trans (measureReal_union_le _ _)
  exact all.trans ((add_le_add plus (neg.trans (exp_le_exp.mpr (by simpa only [neg_mul] using expo)))).trans_eq (by ring))

end GTAll.Clocks
