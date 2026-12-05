import GTAll.ClockRowVariance

namespace GTAll.Clocks

open Finset MeasureTheory GTAll.Rows

theorem ring_mono {j : ℕ} (x : Fin j → ℝ) : Monotone (fun u => ringCount u x) := by
  intro u v h
  apply card_le_card
  intro i hi
  simp only [ringCount,mem_filter,mem_univ,true_and,expired,decide_eq_true_eq] at hi ⊢
  exact hi.trans h

theorem inactive_range (j : ℕ) (u : ℝ) (w : (Fin j → ℝ) × ℕ) :
    inactiveEnds j u w∈Set.Icc 0 (j:ℝ) := by
  have sz : (ringCount u w.1:ℝ)≤j := by exact_mod_cast count_le_degree u w.1
  unfold inactiveEnds; split_ifs <;> constructor <;>
    linarith [Nat.cast_nonneg (α:=ℝ) (ringCount u w.1),Nat.cast_nonneg (α:=ℝ) j]

theorem inactive_decrement (j : ℕ) {u v : ℝ} (h : u≤v) (w : (Fin j → ℝ) × ℕ) :
    0 ≤ inactiveEnds j u w-inactiveEnds j v w ∧
      inactiveEnds j u w-inactiveEnds j v w≤j*((ringCount v w.1:ℝ)-ringCount u w.1) := by
  have inc : ringCount u w.1≤ringCount v w.1 := ring_mono w.1 h
  have incR : (ringCount u w.1:ℝ)≤ringCount v w.1 := by exact_mod_cast inc
  have iu := inactive_range j u w
  have iv := inactive_range j v w
  constructor
  · unfold inactiveEnds
    have size : (ringCount u w.1:ℝ)≤j := by exact_mod_cast count_le_degree u w.1
    split_ifs <;> linarith
  · rcases inc.eq_or_lt with eq|lt
    · simp [inactiveEnds,eq]
    · have gap : (1:ℝ)≤(ringCount v w.1:ℝ)-ringCount u w.1 := by
        have b : (ringCount u w.1:ℝ)+1≤ringCount v w.1 := by exact_mod_cast lt
        linarith
      nlinarith [iu.2,iv.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr gap)]

theorem parameter_lipschitz {u v : ℝ} (hu : 0≤u) (h : u≤v) : hitProb v-hitProb u≤v-u := by
  have small := Real.add_one_le_exp (u-v)
  have factor : Real.exp (-v)=Real.exp (-u)*Real.exp (u-v) := by rw [←Real.exp_add]; congr 1; ring
  have bound : 0≤1-Real.exp (u-v) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))
  have le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  dsimp [hitProb]; rw [factor]
  nlinarith [mul_nonneg (sub_nonneg.mpr le) bound]

theorem mean_inactive_lipschitz (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {u v : ℝ} (hu : 0≤u) (h : u≤v) :
    let M := clockRowLaw j ν
    (∫ w,inactiveEnds j u w ∂M)-(∫ w,inactiveEnds j v w ∂M)∈Set.Icc 0 ((j:ℝ)^2*(v-u)) := by
  let M := clockRowLaw j ν
  let K (t : ℝ) (w : (Fin j → ℝ) × ℕ) := (ringCount t w.1:ℝ)
  have ix (t : ℝ) : Integrable (K t) M := by
    simpa [K] using Integrable.mul_prod (clock_function_integrable j t (fun k => (k:ℝ))) (integrable_const (μ:=ν) (1:ℝ))
  have mean (t : ℝ) (ht : 0≤t) : (∫ w,K t w ∂M)=j*hitProb t := by
    have e := integral_prod_mul (μ:=Measure.pi (fun _ : Fin j => lifetime)) (ν:=ν)
      (fun x => (ringCount t x:ℝ)) (fun _ => (1:ℝ))
    simp only [mul_one,integral_const,measureReal_univ_eq_one,one_smul] at e
    change (∫ w : (Fin j → ℝ) × ℕ,(ringCount t w.1:ℝ) ∂(Measure.pi (fun _ : Fin j => lifetime)).prod ν)=_
    rw [e,clock_payoff j ht (fun k => (k:ℝ))]
    simpa using (factorial_payoffs (hitProb t) j 0).1
  dsimp only
  rw [←integral_sub (inactive_integrable _ _ _) (inactive_integrable _ _ _)]
  constructor
  · exact integral_nonneg (fun w => (inactive_decrement j h w).1)
  · apply (integral_mono ((inactive_integrable j u ν).sub (inactive_integrable j v ν)) (((ix v).sub (ix u)).const_mul (j:ℝ))
      (fun w => (inactive_decrement j h w).2)).trans
    rw [integral_const_mul]
    change (j:ℝ)*(∫ w,K v w-K u w ∂M)≤_
    rw [integral_sub (ix v) (ix u),mean _ (hu.trans h),mean _ hu]
    nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) (sub_nonneg.mpr (parameter_lipschitz hu h))]

end GTAll.Clocks
