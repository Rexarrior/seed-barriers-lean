import GTAll.PrescribedBrownianProjectionFactors
import Mathlib.Probability.Variance

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Classical

/-- The probabilities in the physical characteristic-function product sum to
one, center each full time-vector row, and give exactly the second moment of
the projected field. The common row jump bound holds even for patterns having
zero probability. -/
theorem physical_projection_row_moments {n : ℕ} {I : Type} [Fintype I] (j : Fin n → ℕ)
    (S : Finset (Fin n)) (ν : Measure ℕ) [IsProbabilityMeasure ν] (t m : I → ℝ) :
    let marks i (z : (Fin (j i) → ℝ) × ℕ) := fun a : I => firstOrdinaryHit (j i) (t a) z
    let P i := clockRowLaw (j i) ν
    let p i (u : I → Bool) := ((P i).map (marks i)).real {u}
    let y i (u : I → Bool) := if i∈S then 0 else ∑ a,m a*((if u a then (j i:ℝ) else 0)-ordinaryMean (j i) ν (t a))
    (∀ i,(∀ u,0≤p i u) ∧ (∑ u,p i u)=1 ∧ (∑ u,p i u*y i u)=0 ∧ ∀ u,|y i u|≤(∑ a,|m a|)*j i) ∧
    (∑ i,∑ u,p i u*(y i u)^2)=∫ z,(∑ a,m a*ordinaryField j S ν (t a) z)^2 ∂Measure.pi P := by
  classical
  intro marks P p y
  let R i := (P i).map (marks i)
  let f i z := y i (marks i z)
  let F (i : Fin n) (z : ∀ v,(Fin (j v) → ℝ) × ℕ) := f i (z i)
  have mm i : Measurable (marks i) := measurable_pi_iff.mpr fun a => first_ordinary_hit_measurable _ _
  letI (i : Fin n) : IsProbabilityMeasure (R i) := isProbabilityMeasure_map (mm i).aemeasurable
  have fm i : Measurable (f i) := (measurable_of_countable (y i)).comp (mm i)
  have discreteMean (i : Fin n) (g : (I → Bool) → ℝ) :
      (∫ z,g (marks i z) ∂P i)=∑ u,p i u*g u := by
    rw [←integral_map (mm i).aemeasurable (measurable_of_countable g).aestronglyMeasurable,
      integral_fintype _ Integrable.of_finite]
    simp only [p,smul_eq_mul]
  have mass i : (∑ u,p i u)=1 := by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul,mul_one] using (discreteMean i (fun _ => 1)).symm
  have zero i : (∫ z,f i z ∂P i)=0 := by
    by_cases h : i∈S
    · simp [f,y,h]
    · have int a : Integrable (fun z => m a*(ordinaryLoss (j i) (t a) z-ordinaryMean (j i) ν (t a))) (P i) := ((ordinary_mean_bounds (j i) ν (t a)).1.sub (integrable_const (ordinaryMean (j i) ν (t a)))).const_mul (m a)
      change (∫ z,y i (marks i z) ∂P i)=0
      simp only [y,h,if_false,marks]
      change (∫ z,∑ a,m a*(ordinaryLoss (j i) (t a) z-ordinaryMean (j i) ν (t a)) ∂P i)=0
      rw [integral_finset_sum _ (fun a _ => int a)]
      apply sum_eq_zero
      intro a _
      rw [integral_const_mul,integral_sub (ordinary_mean_bounds _ _ _).1 (integrable_const _),integral_const]
      simp [P,ordinaryMean]
  have jump (i : Fin n) (u : I → Bool) : |y i u|≤(∑ a,|m a|)*j i := by
    by_cases h : i∈S
    · simp only [y,h,if_true,abs_zero]; positivity
    · simp only [y,h,if_false,sum_mul]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro a _
      rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have b := (ordinary_mean_bounds (j i) ν (t a)).2
      cases bit : u a <;> simp only [Bool.false_eq_true,if_false,if_true] <;> apply abs_le.mpr <;>
        constructor <;> linarith only [b.1,b.2,Nat.cast_nonneg (j i) (α:=ℝ)]
  refine ⟨fun i => ⟨fun _ => measureReal_nonneg,mass i,(discreteMean i (y i)).symm.trans (zero i),jump i⟩,?_⟩
  let Q := Measure.pi P
  have proj i := coordinate_law P i
  have pull i (g : ((Fin (j i) → ℝ) × ℕ) → ℝ) (hg : Measurable g) :
      (∫ z,g (z i) ∂Q)=∫ z,g z ∂P i := by
    rw [←(proj i).map_eq,integral_map (proj i).aemeasurable hg.aestronglyMeasurable]
  have flp i : MemLp (F i) 2 Q := by
    apply MemLp.of_bound ((fm i).comp (measurable_pi_apply i)).aestronglyMeasurable ((∑ a,|m a|)*j i)
    exact .of_forall (fun z => by simpa only [Real.norm_eq_abs] using jump i (marks i (z i)))
  have fzero i : (∫ z,F i z ∂Q)=0 := (pull i (f i) (fm i)).trans (zero i)
  have sumzero : (∫ z,(∑ i,F i) z ∂Q)=0 := by
    simp only [sum_apply,integral_finset_sum _ (fun i _ => (flp i).integrable one_le_two),fzero,sum_const_zero]
  have ind : iIndepFun (fun i : Fin n => Function.eval i) Q := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (proj i).aemeasurable)).mpr
    simp only [fun i => (proj i).map_eq]; exact Measure.map_id
  have vs := IndepFun.variance_sum (s:=univ) (X:=F) (fun i _ => flp i) (fun i _ k _ ne => (ind.indepFun ne).comp (fm i) (fm k))
  have rows (i : Fin n) : (∑ u,p i u*(y i u)^2)=variance (F i) Q := by
    rw [variance_of_integral_eq_zero (flp i).aestronglyMeasurable.aemeasurable (fzero i)]
    exact (discreteMean i (fun u => (y i u)^2)).symm.trans (pull i (fun z => (f i z)^2) ((fm i).pow_const 2)).symm
  rw [show (∑ i,∑ u,p i u*(y i u)^2)=∑ i,variance (F i) Q from sum_congr rfl (fun i _ => rows i),←vs,
    variance_of_integral_eq_zero (memLp_finset_sum' univ (fun i _ => flp i)).aestronglyMeasurable.aemeasurable sumzero]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  apply congrArg (fun x : ℝ => x^2)
  simp only [sum_apply,ordinaryField,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases yes : i∈S <;> simp [F,f,y,marks,ordinaryLoss,yes]
end GTAll.Clocks
