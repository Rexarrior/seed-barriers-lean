import GTAll.ERMarkedVariance
import Mathlib.Probability.Variance
import Mathlib.Probability.Integration

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory

/-- A finite component partition accounts once for equal-component pairs.
    The remaining pairs are paid by an independent exterior copy whose
    payoff is dominated by the total graph payoff. The comparison and
    the deleted-component independence are explicit preconditions for
    applications to a random graph. -/
theorem component_variance_split {Ω C : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype C] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : C → ℝ) (present : C → Ω → ℝ) (exterior : C → Ω → ℝ)
    (mass : Ω → ℝ) (nn : ∀ c,0≤z c) (on : ∀ c x,0≤present c x)
    (total : ∀ x,mass x=∑ c,z c*present c x)
    (partition : ∀ c x,present c x*mass x=present c x*z c+present c x*exterior c x)
    (law : ∀ c,IndepFun (present c) (exterior c) μ)
    (dom : ∀ c x,exterior c x≤mass x) :
    variance mass μ≤∫ x,∑ c,(z c)^2*present c x ∂μ := by
  let E := ∫ x,mass x ∂μ
  let p (c : C) := ∫ x,present c x ∂μ
  have average : (∑ c,z c*p c)=E := by
    change _=∫ x,mass x ∂μ
    rw [show mass=fun x => ∑ c,z c*present c x from funext total,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    simp only [integral_const_mul,p]
  have product (c : C) : (∫ x,present c x*exterior c x ∂μ)≤p c*E := by
    change integral μ (present c*exterior c)≤p c*E
    rw [(law c).integral_mul_of_integrable Integrable.of_finite Integrable.of_finite]
    exact mul_le_mul_of_nonneg_left (integral_mono Integrable.of_finite Integrable.of_finite (dom c))
      (integral_nonneg (on c))
  have squares (x) : (mass x)^2=(∑ c,(z c)^2*present c x)+∑ c,z c*(present c x*exterior c x) := by
    calc
      _ = (∑ c,z c*present c x)*mass x := by rw [←total,pow_two]
      _ = ∑ c,((z c)^2*present c x+z c*(present c x*exterior c x)) := by
        rw [sum_mul]; apply sum_congr rfl; intro c _
        rw [mul_assoc,partition,mul_add]; ring
      _ = _ := sum_add_distrib
  have off : (∫ x,∑ c,z c*(present c x*exterior c x) ∂μ)≤E^2 := by
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    simp only [integral_const_mul]
    exact (sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (product c) (nn c))).trans_eq (by
      simp only [←mul_assoc,←sum_mul,average,pow_two])
  rw [variance_def' ((memLp_two_iff_integrable_sq (measurable_of_countable mass).aestronglyMeasurable).mpr Integrable.of_finite)]
  change (∫ x,(mass x)^2 ∂μ)-E^2≤_
  simp_rw [squares]
  rw [integral_add Integrable.of_finite Integrable.of_finite]
  linarith only [off]

end GTAll.Quenched
