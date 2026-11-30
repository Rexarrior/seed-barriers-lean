import GTAll.ReferenceWeightedFactors
import GTAll.AnnealedGaussianTail
import Mathlib.Probability.Integration

namespace GTAll.GaussianLimit
open MeasureTheory ProbabilityTheory Finset Filter Topology
open Classical

/-- Exact second moment of the heterogeneous weighted centered Bernoulli
law, using the pairwise independence of the actual coordinates. -/
theorem weighted_bernoulli_second_moment {I : Type*} [Fintype I] (b : I → Measure Bool)
    [∀ i,IsProbabilityMeasure (b i)] (a : I → ℝ) :
    let μ := (Measure.pi b).map (weightedBernoulli b a)
    Integrable (fun x : ℝ => x^2) μ ∧
      (∫ x : ℝ,x^2 ∂μ)=∑ i,(b i).real {true}*(1-(b i).real {true})*(a i)^2 := by
  intro μ
  let P := Measure.pi b
  let p i := (b i).real {true}
  let f i (v : Bool) := ((if v then 1 else 0)-p i)*a i
  let X i (y : I → Bool) := f i (y i)
  have proj (i : I) := GTAll.Clocks.coordinate_law b i
  have ind : iIndepFun (fun i : I => Function.eval i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (proj i).aemeasurable)).mpr
    simp only [fun i => (proj i).map_eq]; exact Measure.map_id
  have pull (i : I) (g : Bool → ℝ) : (∫ y : I → Bool,g (y i) ∂P)=∫ u,g u ∂b i := by
    rw [←(proj i).map_eq,integral_map (proj i).aemeasurable (measurable_of_countable g).aestronglyMeasurable]
  have no (i : I) : (b i).real {false}=1-p i := by
    rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext x; cases x <;> simp,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
  have mean i : (∫ y,X i y ∂P)=0 := by
    rw [show (∫ y,X i y ∂P)=∫ v,f i v ∂b i from pull i (f i),integral_fintype _ Integrable.of_finite,Fintype.sum_bool]
    simp [f,no,p,smul_eq_mul]; ring
  have second i : (∫ y,(X i y)^2 ∂P)=p i*(1-p i)*(a i)^2 := by
    rw [show (∫ y,(X i y)^2 ∂P)=∫ v,(f i v)^2 ∂b i from pull i (fun v => (f i v)^2),integral_fintype _ Integrable.of_finite,Fintype.sum_bool]
    simp [f,no,p,smul_eq_mul]; ring
  have cross (i j : I) (ne : i≠j) : (∫ y,X i y*X j y ∂P)=0 := by
    have law : IndepFun (X i) (X j) P := (ind.indepFun ne).comp (measurable_of_countable (f i)) (measurable_of_countable (f j))
    change (∫ y,(X i * X j) y ∂P)=0
    rw [law.integral_mul_of_integrable Integrable.of_finite Integrable.of_finite,mean,zero_mul]
  have expand (y : I → Bool) : (weightedBernoulli b a y)^2=∑ i,∑ j,X i y*X j y := by
    change (∑ i,X i y)^2=_
    rw [pow_two,sum_mul]
    simp only [mul_sum]
  have meas := (measurable_of_countable (weightedBernoulli b a)).aemeasurable (μ:=P)
  have sqm := (continuous_pow 2 (M:=ℝ)).aestronglyMeasurable (μ:=μ)
  refine ⟨(integrable_map_measure sqm meas).mpr Integrable.of_finite,?_⟩
  change (∫ x : ℝ,x^2 ∂P.map (weightedBernoulli b a))=_
  rw [integral_map meas sqm]
  simp_rw [expand,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i (fun j _ ne => cross i j ne.symm) (by simp),←show (fun y => (X i y)^2)=(fun y => X i y*X i y) by funext; ring]
  exact second i

/-- Scalar Gaussian upper tails of the actual weighted Bernoulli law for a
varying finite array; integrability and tightness follow from the row law. -/
theorem weighted_gaussian_tail_limit (I : ℕ → Type*) [∀ n,Fintype (I n)]
    (b : ∀ n,I n → Measure Bool) [∀ n i,IsProbabilityMeasure (b n i)] (a : ∀ n,I n → ℝ)
    (m : ℕ → ℝ) {v : ℝ} (vp : 0<v) (size : ∀ n i,|a n i|≤m n)
    (small : Tendsto m atTop (𝓝 0))
    (var : Tendsto (fun n => ∑ i,(b n i).real {true}*(1-(b n i).real {true})*(a n i)^2) atTop (𝓝 v))
    (x : ℝ) :
    Tendsto (fun n => ((Measure.pi (b n)).map (weightedBernoulli (b n) (a n))).real (Set.Ici (-x)))
      atTop (𝓝 (standardCDF (x/Real.sqrt v))) := by
  let P n := (Measure.pi (b n)).map (weightedBernoulli (b n) (a n))
  letI (n : ℕ) : IsProbabilityMeasure (P n) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let μ (n : ℕ) : ProbabilityMeasure ℝ := ⟨P n,inferInstance⟩
  apply gaussian_upper_tail_limit μ vp (weighted_array_characteristic I b a m v size small var) (v+1) (by positivity) _ x
  filter_upwards [var.eventually (gt_mem_nhds (lt_add_one v))] with n bound
  have row := weighted_bernoulli_second_moment (b n) (a n)
  exact ⟨row.1,row.2.le.trans bound.le⟩

end GTAll.GaussianLimit
