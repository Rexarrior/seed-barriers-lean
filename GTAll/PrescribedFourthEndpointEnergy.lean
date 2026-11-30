import GTAll.PrescribedFourthGhost
import Mathlib.Probability.Variance
namespace GTAll.Path
open MeasureTheory ProbabilityTheory Finset
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The diagonal fourth moments and square of total second moments bound
the endpoint energy for independent rows. Each diagonal is charged once. -/
theorem independent_endpoint_energy (X : ι → Ω → ℝ) (hm : ∀ i,Measurable (X i))
    (hi : iIndepFun X μ) (hl : ∀ i,MemLp (X i) 4 μ) :
    (∫ x,(∑ i,(X i x)^2)^2 ∂μ) ≤ ∑ i,(∫ x,(X i x)^4 ∂μ)+(∑ i,∫ x,(X i x)^2 ∂μ)^2 := by
  let Y (i : ι) (x : Ω) := (X i x)^2
  have ly (i : ι) : MemLp (Y i) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((hm i).pow_const 2).aestronglyMeasurable).mpr
    change Integrable (fun x => ((X i x)^2)^2) μ
    simpa only [←pow_mul] using integral_fourth (hl i)
  have total := memLp_finset_sum' univ (fun i _ => ly i)
  have indep : iIndepFun Y μ := hi.comp (fun _ (v : ℝ) => v^2) (fun _ => measurable_id.pow_const 2)
  have raw := IndepFun.variance_sum (s:=univ) (fun i _ => ly i) (fun i _ j _ ne => indep.indepFun ne)
  have limit (i : ι) : variance (Y i) μ≤∫ x,(X i x)^4 ∂μ := by
    rw [variance_def' (ly i)]
    change (∫ x,((X i x)^2)^2 ∂μ)-(∫ x,Y i x ∂μ)^2≤_
    have reduce (x : Ω) : ((X i x)^2)^2=(X i x)^4 := by ring
    simp_rw [reduce]
    exact sub_le_self _ (sq_nonneg (∫ x,Y i x ∂μ))
  have bound := raw.trans_le (sum_le_sum (fun i _ => limit i))
  rw [variance_def' total] at bound
  simp only [Pi.pow_apply,Finset.sum_apply,integral_finset_sum _ (fun i _ => (ly i).integrable one_le_two)] at bound
  exact (sub_le_iff_le_add.mp bound)
end GTAll.Path
