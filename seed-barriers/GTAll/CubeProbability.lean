import GTAll.PrivateTheorem
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace GTAll.Revealment

open MeasureTheory Finset
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def coin (p : ℝ) (hp : p≤1) : Measure Bool :=
  (PMF.bernoulli (ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp)).toMeasure

instance (p : ℝ) (hp : p≤1) : IsProbabilityMeasure (coin p hp) := by unfold coin; infer_instance

theorem coin_atom (p : ℝ) (h0 : 0≤p) (h1 : p≤1) (b : Bool) :
    (coin p h1).real {b}=weight p b := by
  rw [measureReal_def,coin,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.bernoulli_apply]
  cases b <;> simp [weight,ENNReal.toReal_ofReal h0,ENNReal.toReal_sub_of_le
    (by simpa using ENNReal.ofReal_le_ofReal h1 : ENNReal.ofReal p≤1) ENNReal.one_ne_top]

noncomputable def cube (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) :=
  Measure.pi (fun i => coin (p i) (hp i).2.le)

instance (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) : IsProbabilityMeasure (cube p hp) := by
  unfold cube; infer_instance

omit [DecidableEq ι] in
theorem cube_atom (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (b : Bits ι) :
    (cube p hp).real {b}=mass p b := by
  rw [measureReal_def,cube,←Set.univ_pi_singleton,Measure.pi_pi,ENNReal.toReal_prod]
  exact prod_congr rfl (fun i _ => coin_atom _ (hp i).1.le (hp i).2.le _)

theorem cube_integral (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (f : Bits ι → ℝ) :
    ∫ b,f b ∂cube p hp=expect p f := by simp only [integral_fintype _ Integrable.of_finite,cube_atom,smul_eq_mul,expect]

theorem cube_joint_integral (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) (F : Bits ι × Ω → ℝ)
    (hF : Integrable F ((cube p hp).prod μ)) :
    ∫ w,F w ∂(cube p hp).prod μ=joint p μ (fun b v => F (b,v)) := by
  rw [integral_prod F hF,cube_integral]; rfl

omit [DecidableEq ι] in
/-- Nondegeneracy of the bit biases makes every configuration an atom of positive mass.
    A global L² hypothesis therefore gives L² on every private-input section. -/
theorem square_sections (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) {f : Bits ι × Ω → ℂ}
    (h : MemLp f 2 ((cube p hp).prod μ)) (b : Bits ι) :
    MemLp (fun v => f (b,v)) 2 μ := by
  have bp : 0<mass p b := by
    apply prod_pos; intro i _
    cases e : b i <;> simp [weight,(hp i).1,sub_pos.mpr (hp i).2]
  have ne : cube p hp {b}≠0 := fun eq => by
    rw [← cube_atom p hp b,measureReal_def,eq,ENNReal.toReal_zero] at bp; exact lt_irrefl _ bp
  have m := ae_iff_of_countable.mp h.1.prodMk_left b ne
  apply (memLp_two_iff_integrable_sq_norm m).mpr
  exact ae_iff_of_countable.mp ((memLp_two_iff_integrable_sq_norm h.1).mp h).prod_right_ae b ne

theorem query_event (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1) {α : Type*}
    (T : Ω → Tree ι α) (jm : ∀ b A,MeasurableSet {v | ((T v).run b).1=A}) (i : ι) :
    addressProbability p μ T i=((cube p hp).prod μ).real {w | i∈((T w.2).run w.1).1} := by
  let ev (b : Bits ι) := {v | i∈((T v).run b).1}
  have em (b : Bits ι) : MeasurableSet (ev b) := by
    have e : ev b=⋃ A : Finset ι,⋃ (_ : i∈A),{v | ((T v).run b).1=A} := by ext v; simp [ev]
    rw [e]; exact MeasurableSet.iUnion (fun A => MeasurableSet.iUnion (fun _ => jm b A))
  let s := {w : Bits ι × Ω | i∈((T w.2).run w.1).1}
  have sm : MeasurableSet s := by
    have e : s=⋃ b : Bits ι,({b}:Set (Bits ι)) ×ˢ ev b := by ext w; simp [s,ev]
    rw [e]; exact MeasurableSet.iUnion (fun b => (measurableSet_singleton _).prod (em b))
  have eq (b : Bits ι) : (∫ v,(if i∈((T v).run b).1 then 1 else 0 : ℝ) ∂μ)=μ.real (ev b) := by
    have f (v : Ω) : (if i∈((T v).run b).1 then 1 else 0 : ℝ)=(ev b).indicator (fun _ => (1:ℝ)) v := by
      by_cases h : i∈((T v).run b).1 <;> simp [Set.indicator_apply,ev,h]
    simp_rw [f]
    rw [integral_indicator (em b),setIntegral_const]; simp
  change expect p (fun b => ∫ v,(if i∈((T v).run b).1 then 1 else 0 : ℝ) ∂μ)=_
  simp_rw [eq]
  rw [←cube_integral p hp,measureReal_def,Measure.prod_apply sm]
  exact integral_toReal (measurable_of_countable _).aemeasurable (.of_forall fun b => measure_lt_top _ _)

end GTAll.Revealment
