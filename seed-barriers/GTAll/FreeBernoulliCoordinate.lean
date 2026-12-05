import GTAll.ComponentColumns
import Mathlib.Probability.Integration

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conditional multiplication by a fresh bit on an arbitrary finite
    Bernoulli product, including edge probabilities 0 and 1. -/
theorem independent_free_bit (μ : Measure Bool) [IsProbabilityMeasure μ]
    (a : I) (f : (I → Bool) → ℝ) (g : Bool → ℝ)
    (unread : ∀ x y,(∀ b,b≠a → x b=y b) → f x=f y) :
    let P := Measure.pi (fun _ : I => μ)
    (∫ x,f x*g (x a) ∂P)=(∫ x,f x ∂P)*(∫ b,g b ∂μ) := by
  let P := Measure.pi (fun _ : I => μ)
  let S := (univ : Finset I).erase a
  let T := ({a} : Finset I)
  have mp (i : I) := GTAll.Clocks.coordinate_law (fun _ : I => μ) i
  have coords : iIndepFun (fun i : I => Function.eval i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mp i).aemeasurable)).mpr
    simp only [fun i => (mp i).map_eq]; exact Measure.map_id
  have off : Disjoint S T := by simp [S,T]
  have ind := coords.indepFun_finset S T off (fun i => (mp i).measurable)
  let F (q : ↥S → Bool) := f (fun i => if hi : i∈S then q ⟨i,hi⟩ else false)
  let G (q : ↥T → Bool) := g (q ⟨a,mem_singleton_self _⟩)
  have fl (x : I → Bool) : F (fun i : ↥S => x i)=f x := by
    apply unread; intro i hi
    simp [S,hi]
  have gl (x : I → Bool) : G (fun i : ↥T => x i)=g (x a) := rfl
  have both := ind.comp (measurable_of_countable F) (measurable_of_countable G)
  have claim := both.integral_mul (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable
  have right : (∫ x,g (x a) ∂P)=∫ b,g b ∂μ := by
    have law : P.map (Function.eval a)=μ := (mp a).map_eq
    rw [←law,integral_map (mp a).aemeasurable (measurable_of_countable g).aestronglyMeasurable]
  change (∫ x,F (fun i : ↥S => x i)*G (fun i : ↥T => x i) ∂P)=
    (∫ x,F (fun i : ↥S => x i) ∂P)*(∫ x,G (fun i : ↥T => x i) ∂P) at claim
  simpa only [fl,gl,right] using claim

noncomputable def centeredMark (p : ℝ) (b : Bool) := (if b=true then (1:ℝ) else 0)-p

/-- Mean and second moment of the one-bit centered innovation on its
    actual Boolean law, with no division by p. -/
theorem centered_mark_moments (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let p := μ.real {true}
    (∫ b,centeredMark p b ∂μ)=0 ∧ (∫ b,(centeredMark p b)^2 ∂μ)=p*(1-p) := by
  let p := μ.real {true}
  let Y (b : Bool) : ℝ := if b=true then 1 else 0
  have mean : (∫ b,Y b ∂μ)=p := by
    have e : Y=({true} : Set Bool).indicator (fun _ => (1:ℝ)) := by funext b; cases b <;> simp [Y,Set.indicator_apply]
    rw [e,integral_indicator (measurableSet_singleton _),setIntegral_const]; simp [p]
  have first : (∫ b,centeredMark p b ∂μ)=0 := by
    change (∫ b,Y b-p ∂μ)=0
    rw [integral_sub Integrable.of_finite (integrable_const _),mean,integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have poly : (fun b => (centeredMark p b)^2)=fun b => (1-2*p)*Y b+p^2 := by
    funext b; cases b
    · simp [Y,centeredMark]
    · simp [Y,centeredMark]; ring
  refine ⟨first,?_⟩
  change (∫ b,(centeredMark p b)^2 ∂μ)=p*(1-p)
  rw [poly,integral_add Integrable.of_finite (integrable_const _),integral_const_mul,mean,integral_const,measureReal_univ_eq_one,one_smul]
  ring

end GTAll.Quenched
