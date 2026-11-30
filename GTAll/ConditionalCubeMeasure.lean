import GTAll.AttainedConditionalAtom
import GTAll.CubeProbability
import Mathlib.Probability.ConditionalProbability

namespace GTAll.Energy
open Finset MeasureTheory ProbabilityTheory GTAll.Revealment
open Classical

/-- An event-normalized cube expectation is the Bochner integral under
    mathlib's conditional probability measure. This also fixes the agreed
    zero-measure convention for rows absent from the experiment. -/
theorem conditional_cube_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (keep : Bits ι → Bool) (f : Bits ι → ℝ) :
    let E (g : Bits ι → ℝ) := GTAll.Revealment.expect p (fun x => if keep x then g x else 0)
    E f / E (fun _ => 1) = ∫ x,f x ∂cond (cube p hp) {x | keep x=true} := by
  let P := cube p hp
  let H := {x | keep x=true}
  let E (g : Bits ι → ℝ) := GTAll.Revealment.expect p (fun x => if keep x then g x else 0)
  have repr (g : Bits ι → ℝ) : E g=∫ x in H,g x ∂P := by
    have eq : (fun x => if keep x then g x else 0)=H.indicator g := by
      funext x
      cases h : keep x <;> simp [Set.indicator_apply,H,h]
    change GTAll.Revealment.expect p (fun x => if keep x then g x else 0)=_
    rw [eq,←cube_integral p hp,integral_indicator MeasurableSet.of_discrete]
  change E f/E (fun _ => 1) = ∫ x,f x ∂cond P H
  rw [repr,repr,setIntegral_const,smul_eq_mul,mul_one,ProbabilityTheory.cond,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,measureReal_def,div_eq_mul_inv,mul_comm]

/-- Inner pre-service averages are conditional integrals on exactly the
    observed finite record, with the Bernoulli weights of the graph. -/
theorem weighted_fiber_conditional {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ]
    {p : ℝ} (hp : 0<p) (h1 : p<1) (tag : Bits ι → τ) (f : Bits ι → ℝ) (t : τ) :
    weightedFiber tag (mass (fun _ => p)) f t =
      ∫ x,f x ∂cond (cube (fun _ => p) (fun _ => ⟨hp,h1⟩)) {x | tag x=t} := by
  rw [←event_mean_on_atom]
  simpa only [decide_eq_true_eq] using
    conditional_cube_integral (fun _ => p) (fun _ => ⟨hp,h1⟩) (fun x => decide (tag x=t)) f

end GTAll.Energy
