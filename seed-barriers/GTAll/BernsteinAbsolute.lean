import GTAll.BernsteinProduct

namespace GTAll.Concentration

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Topology

/-- Includes zero variance budgets by continuity from positive budgets. -/
theorem bernstein_limit {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i,MeasurableSpace (Ω i)]
    (P : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)] (X : ∀ i,Ω i → ℝ)
    (mx : ∀ i,Measurable (X i)) {B V e : ℝ} (b0 : 0<B) (v0 : 0≤V) (e0 : 0<e)
    (bounded : ∀ i x,|X i x|≤B) (centered : ∀ i,∫ x,X i x ∂P i=0)
    (budget : ∑ i,variance (X i) (P i)≤V) :
    (Measure.pi P).real {w | e≤∑ i,X i (w i)}≤Real.exp (-(e^2)/(2*(V+B*e/3))) := by
  have cont : ContinuousAt (fun v : ℝ => Real.exp (-(e^2)/(2*(v+B*e/3)))) V := by
    fun_prop (disch := positivity)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (cont.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] V) _)
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact product_bernstein P X mx b0.le (v0.trans_lt hv) e0 bounded centered (budget.trans hv.le)

/-- A two-sided bound for independent original rows, centered at their
    actual expectations and with the summed true variance in the budget. -/
theorem centered_product_bernstein {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i,MeasurableSpace (Ω i)]
    (P : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)] (Y : ∀ i,Ω i → ℝ)
    (my : ∀ i,Measurable (Y i)) {B V e : ℝ} (b0 : 0<B) (v0 : 0≤V) (e0 : 0<e)
    (bounded : ∀ i x,Y i x∈Set.Icc 0 B) (budget : ∑ i,variance (Y i) (P i)≤V) :
    (Measure.pi P).real {w | e≤|(∑ i,Y i (w i))-(∑ i,∫ x,Y i x ∂P i)|}≤
      2*Real.exp (-(e^2)/(2*(V+B*e/3))) := by
  classical
  let m := fun i => ∫ x,Y i x ∂P i
  let X := fun i x => Y i x-m i
  have iy (i) : Integrable (Y i) (P i) := (integrable_const (μ:=P i) B).mono'
    (my i).aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bounded i x).1]; exact (bounded i x).2))
  have zero (i) : (∫ x,X i x ∂P i)=0 := by simp [X,m,integral_sub (iy i) (integrable_const _)]
  have bound (i x) : |X i x|≤B := by
    have pos : 0≤m i := integral_nonneg (fun y => (bounded i y).1)
    have upper : m i≤B := by simpa using integral_mono (iy i) (integrable_const (μ:=P i) B) (fun y => (bounded i y).2)
    dsimp [X]; rw [abs_le]; constructor <;> linarith [(bounded i x).1,(bounded i x).2]
  have mx (i) : Measurable (X i) := (my i).sub measurable_const
  have vx (i) : variance (X i) (P i)=variance (Y i) (P i) := by
    rw [variance_of_integral_eq_zero (mx i).aemeasurable (zero i),variance_eq_integral (my i).aemeasurable]
  have vb : ∑ i,variance (X i) (P i)≤V := by simpa only [vx] using budget
  have left := bernstein_limit P X mx b0 v0 e0 bound zero vb
  let N := fun i x => -(X i x)
  have nzero (i) : (∫ x,N i x ∂P i)=0 := by simp [N,integral_neg,zero]
  have nv (i) : variance (N i) (P i)=variance (X i) (P i) := by
    rw [variance_of_integral_eq_zero (mx i).neg.aemeasurable (nzero i),variance_of_integral_eq_zero (mx i).aemeasurable (zero i)]
    simp [N]
  have right := bernstein_limit P N (fun i => (mx i).neg) b0 v0 e0 (fun i x => by simpa [N] using bound i x)
    nzero (by simpa only [nv] using vb)
  have inc : {w : ∀ i,Ω i | e≤|(∑ i,Y i (w i))-(∑ i,∫ x,Y i x ∂P i)|} ⊆
      {w : ∀ i,Ω i | e≤∑ i,X i (w i)} ∪ {w : ∀ i,Ω i | e≤∑ i,N i (w i)} := by
    intro w hw
    simp only [Set.mem_union,Set.mem_setOf_eq,X,m,N,sum_sub_distrib,sum_neg_distrib]
    change e≤|_| at hw
    rw [le_abs] at hw
    rcases hw with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  apply (measureReal_mono inc).trans ((measureReal_union_le _ _).trans ?_)
  linarith

end GTAll.Concentration
