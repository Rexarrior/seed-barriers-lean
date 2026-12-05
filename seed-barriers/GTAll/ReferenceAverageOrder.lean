import GTAll.ReferenceEnvironmentFilter
import Mathlib.MeasureTheory.Integral.Prod

namespace GTAll.Quenched
open MeasureTheory Filter Topology Set

/-- Actual conditional averaging over the independent order. A small
exceptional joint event is paid once; the conclusion is a probability
over environments, with no requirement that every seed be typical. -/
theorem conditional_average_price {E O : Type*} [Countable E] [Countable O]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure E) (U : Measure O) [IsProbabilityMeasure P] [IsProbabilityMeasure U]
    (f : E × O → ℝ) {y K ε δ : ℝ} (cap : ∀ z,|f z-y|≤K) (ep : 0<ε) (dp : 0<δ) :
    P.real {z | ε≤|(∫ π,f (z,π) ∂U)-y|}≤(δ+K*(P.prod U).real {s | δ≤|f s-y|})/ε := by
  let X (z : E × O) := |f z-y|
  let A := {s | δ≤X s}
  let V z := ∫ π,X (z,π) ∂U
  have non z : 0≤X z := abs_nonneg _
  have xi : Integrable X (P.prod U) := (integrable_const K).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (non z)]; exact cap z)
  have fi z : Integrable (fun π => f (z,π)) U := (integrable_const (K+|y|)).mono'
    (measurable_of_countable _).aestronglyMeasurable (.of_forall fun π => by
      rw [Real.norm_eq_abs]
      exact (show |f (z,π)|=|(f (z,π)-y)+y| by rw [sub_add_cancel]).le.trans
        ((abs_add _ _).trans (add_le_add_right (cap _) _)))
  have bound z : |(∫ π,f (z,π) ∂U)-y|≤V z := by
    have sub : (∫ π,f (z,π)-y ∂U)=(∫ π,f (z,π) ∂U)-y := by rw [integral_sub (fi z) (integrable_const _)]; simp
    rw [←sub]; simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=U) (fun π => f (z,π)-y)
  have all : (∫ z,V z ∂P)=∫ z,X z ∂P.prod U := (integral_prod _ xi).symm
  have hm := A.to_countable.measurableSet
  have ind := (integrable_const K (μ:=P.prod U)).indicator hm
  have paid : (∫ z,X z ∂P.prod U)≤δ+K*(P.prod U).real A := by
    have h := integral_mono xi ((integrable_const δ).add ind) (fun z => show X z≤δ+A.indicator (fun _ => K) z by
      by_cases mem : z∈A
      · rw [indicator_of_mem mem]; linarith only [cap z,dp,show X z=|f z-y| from rfl]
      · rw [indicator_of_not_mem mem,add_zero]; exact le_of_lt (lt_of_not_ge (show ¬δ≤X z from mem)))
    change (∫ z,X z ∂P.prod U)≤∫ z,δ+A.indicator (fun _ => K) z ∂P.prod U at h
    rw [integral_add (integrable_const _) ind,integral_const,integral_indicator hm,setIntegral_const] at h
    simpa only [measureReal_univ_eq_one,one_smul,smul_eq_mul,one_mul,mul_comm K] using h
  have vi : Integrable V P := xi.integral_prod_left
  have price := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=V) (.of_forall fun z => integral_nonneg fun π => non _) vi ε
  apply (measureReal_mono (μ:=P) (fun z (h : ε≤|(∫ π,f (z,π) ∂U)-y|) => h.trans (bound z))).trans
  apply (le_div_iff₀ ep).mpr
  change P.real {z | ε≤V z}*ε≤δ+K*(P.prod U).real A
  rw [mul_comm _ ε]; exact price.trans (all.le.trans paid)

/-- Convergence in probability on the graph-and-order filter implies
convergence of bounded conditional probabilities averaged over that order
on the graph filter. This includes environment-dependent exact budgets. -/
theorem conditional_average_limit {E O : ℕ → Type*} [∀ n,Countable (E n)] [∀ n,Countable (O n)]
    [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSingletonClass (E n)]
    [∀ n,MeasurableSpace (O n)] [∀ n,MeasurableSingletonClass (O n)]
    (P : ∀ n,Measure (E n)) (U : ∀ n,Measure (O n)) [∀ n,IsProbabilityMeasure (P n)] [∀ n,IsProbabilityMeasure (U n)]
    (f : ∀ n,E n × O n → ℝ) (y K : ℝ) (cap : ∀ n z,|f n z-y|≤K)
    (lim : Tendsto (fun i : (n : ℕ) × (E n × O n) => f i.1 i.2)
       (environmentFilter (fun n => (P n).prod (U n))) (𝓝 y)) :
    Tendsto (fun i : (n : ℕ) × E n => ∫ π,f i.1 (i.2,π) ∂U i.1) (environmentFilter P) (𝓝 y) := by
  apply (environment_limit_iff _ _ _).mpr
  intro ε ep
  apply tendsto_order.mpr
  constructor
  · intro a an; exact .of_forall fun _ => an.trans_le measureReal_nonneg
  · intro b bp
    let δ := ε*b/2
    have dp : 0<δ := half_pos (mul_pos ep bp)
    have event := (environment_limit_iff _ _ _).mp lim δ dp
    have bound := (tendsto_const_nhds (x:=δ)).add (event.const_mul K)
    simp only [mul_zero,add_zero] at bound
    have lo : δ/ε<b := by dsimp [δ]; rw [div_lt_iff₀ ep]; linarith only [mul_pos ep bp]
    filter_upwards [(bound.div_const ε).eventually (gt_mem_nhds lo)] with n cost
    exact (conditional_average_price (P n) (U n) (f n) (cap n) ep dp).trans_lt cost

end GTAll.Quenched
