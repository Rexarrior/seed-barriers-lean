import GTAll.ReferenceWeightedFactors
import GTAll.PrescribedWindowCenteredOrdinary

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Finset Real
open scoped Classical

/-- Exact characteristic function of a linear projection at any finite
collection of observation times. One row supplies all first-hit bits
on its original threshold and clocks, so time coordinates are dependent.
The product is only over independently sampled vertices. -/
theorem physical_linear_projection_factors {n : ℕ} {I : Type*} [Fintype I] (j : Fin n → ℕ)
    (S : Finset (Fin n)) (ν : Measure ℕ) [IsProbabilityMeasure ν] (t m : I → ℝ) (b : ℝ) :
    let marks i (z : (Fin (j i) → ℝ) × ℕ) := fun a : I => firstOrdinaryHit (j i) (t a) z
    let P i := clockRowLaw (j i) ν
    let p i (u : I → Bool) := ((P i).map (marks i)).real {u}
    let y i (u : I → Bool) := if i∈S then 0 else ∑ a,m a*((if u a then (j i:ℝ) else 0)-ordinaryMean (j i) ν (t a))
    (∫ z,Complex.exp (((b*(∑ a,m a*ordinaryField j S ν (t a) z):ℝ):ℂ)*Complex.I) ∂Measure.pi P)=
      ∏ i,∑ u,(p i u:ℂ)*Complex.exp (((b*y i u:ℝ):ℂ)*Complex.I) := by
  classical
  intro marks P p y
  let f (i : Fin n) (u : I → Bool) := Complex.exp (((b*y i u:ℝ):ℂ)*Complex.I)
  have meas (i : Fin n) : Measurable (marks i) := measurable_pi_iff.mpr (fun a => first_ordinary_hit_measurable _ _)
  have localLaw (i) : (∫ z,f i (marks i z) ∂P i)=∑ u,(p i u:ℂ)*f i u := by
    rw [←integral_map (meas i).aemeasurable (measurable_of_countable (f i)).aestronglyMeasurable]
    rw [integral_fintype _ Integrable.of_finite]
    simp only [p,Complex.real_smul]
  have swap (z) : (∑ a,m a*ordinaryField j S ν (t a) z)=∑ i,y i (marks i (z i)) := by
    simp only [ordinaryField,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hit : i∈S
    · simp [y,hit]
    · simp only [y,hit,if_false,ordinaryLoss,marks]
  have path z : Complex.exp (((b*(∑ a,m a*ordinaryField j S ν (t a) z):ℝ):ℂ)*Complex.I)=
      ∏ i,f i (marks i (z i)) := by
    rw [swap,←Complex.exp_sum]
    apply congrArg Complex.exp
    simp only [mul_sum,Complex.ofReal_sum,sum_mul]
  simp_rw [path]
  change _=∏ i,∑ u,(p i u:ℂ)*f i u
  simp_rw [←localLaw]
  letI (i : Fin n) : MeasureSpace ((Fin (j i) → ℝ) × ℕ) := ⟨P i⟩
  letI (i : Fin n) : SigmaFinite (volume : Measure ((Fin (j i) → ℝ) × ℕ)) := by
    change SigmaFinite (clockRowLaw (j i) ν); infer_instance
  exact integral_fintype_prod_eq_prod (Fin n) (fun i z => f i (marks i z))
end GTAll.Clocks
