import GTAll.PrescribedWindowIntervalMoments
import GTAll.PrescribedWindowResidualPath

namespace GTAll.Clocks
open MeasureTheory Filter Finset ProbabilityTheory

private theorem factorial_envelope (j : ℕ) {δ z : ℝ} (dn : 0≤δ) (dz : δ≤z) :
    2*((j:ℝ)*δ+j*(j-1)*δ^2)+2*(j:ℝ)^2*((j:ℝ)*(j-1)*δ*z) ≤
      2*(j:ℝ)*δ+4*(j:ℝ)^4*δ*z := by
  rcases j with _|j
  · simp
  · let J : ℝ := ((j+1:ℕ):ℝ)
    change 2*(J*δ+J*(J-1)*δ^2)+2*J^2*(J*(J-1)*δ*z)≤2*J*δ+4*J^4*δ*z
    have jp : 1≤J := by dsimp only [J]; exact_mod_cast (show 1≤j+1 by omega)
    have a : J*(J-1)≤J^2 := by nlinarith
    have b : J^2≤J^4 := by
      have h : 1≤J^2 := one_le_pow₀ jp
      nlinarith [mul_nonneg (sq_nonneg J) (sub_nonneg.mpr h)]
    have dc : δ^2≤δ*z := by nlinarith [mul_nonneg dn (sub_nonneg.mpr dz)]
    have prod0 := mul_nonneg dn (dn.trans dz)
    have first : J*(J-1)*δ^2≤J^4*(δ*z) := mul_le_mul (a.trans b) dc (sq_nonneg _) (by positivity)
    have second : (J^2*(J*(J-1)))*(δ*z)≤J^4*(δ*z) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left a (sq_nonneg J)).trans_eq (by ring)) prod0
    nlinarith only [first,second]

/-- Unconditional row price of the physical remainder, including thresholds larger than the degree. -/
theorem residual_increment_second_moment (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {l r : ℝ} (ln : 0≤l) (lr : l≤r) :
    (∫ w,(residualLoss j r w-residualLoss j l w)^2 ∂clockRowLaw j ν)≤
      (2*(j:ℝ)+4*(j:ℝ)^4*r)*(r-l) := by
  let P := Measure.pi (fun _ : Fin j => lifetime)
  let M := clockRowLaw j ν
  let D (x : Fin j → ℝ) := (intervalRings l r x:ℝ)
  let Y (x : Fin j → ℝ) := (ringCount r x:ℝ)
  let δ := hitProb r-hitProb l
  let z := hitProb r
  have lp (u : ℝ) : MemLp (residualLoss j u) 2 M := memLp_of_bounded
    (.of_forall fun (w : (Fin j → ℝ) × ℕ) => residual_range j w.2 _ (count_le_degree u w.1))
    (residual_loss_measurable j u).aestronglyMeasurable 2
  have ld : MemLp D 2 P := by
    apply MemLp.of_bound ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (interval_clock_count_measurable j l r)).aestronglyMeasurable (j:ℝ)
    apply Eventually.of_forall
    intro x
    simp only [D,Function.comp_apply,Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast (show intervalRings l r x≤j from (card_filter_le _ _).trans_eq (by simp))
  have ly : MemLp Y 2 P := by
    apply MemLp.of_bound ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_ring j r)).aestronglyMeasurable (j:ℝ)
    apply Eventually.of_forall
    intro x
    simp only [Y,Function.comp_apply,Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast count_le_degree r x
  have cross : Integrable (fun x => D x*(Y x-1)) P := ld.integrable_mul (ly.sub (memLp_const 1))
  let F (x : Fin j → ℝ) := 2*(D x)^2+2*(j:ℝ)^2*(D x*(Y x-1))
  have fi : Integrable F P := (ld.integrable_sq.const_mul 2).add (cross.const_mul _)
  have fi' : Integrable (fun w : (Fin j → ℝ) × ℕ => F w.1) M := by
    simpa only [M,clockRowLaw,mul_one] using fi.mul_prod (integrable_const (μ:=ν) (1:ℝ))
  have upper := integral_mono ((lp r |>.sub (lp l)).integrable_sq) fi' (fun w =>
    residual_crossing_bound j w.2 _ _ _ (interval_ring_decomposition lr w.1) (count_le_degree r w.1))
  change (∫ w,(residualLoss j r w-residualLoss j l w)^2 ∂M)≤_
  apply upper.trans
  change (∫ w : (Fin j → ℝ) × ℕ,F w.1 ∂P.prod ν)≤_
  rw [integral_fun_fst,measureReal_univ_eq_one,one_smul]
  have moments := physical_two_time_factorial_moments j ln lr
  change (∫ x,(D x)^2 ∂P)=_ ∧ (∫ x,D x*(Y x-1) ∂P)=_ at moments
  unfold F
  rw [integral_add (ld.integrable_sq.const_mul 2) (cross.const_mul _),integral_const_mul,integral_const_mul,moments.1,moments.2]
  have dn : 0≤δ := by dsimp only [δ]; rw [←interval_hit_parameter ln lr]; exact measureReal_nonneg
  have zn : 0≤hitProb l := by unfold hitProb; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ln)]
  have dz : δ≤z := by dsimp [δ,z]; linarith
  have zr : z≤r := by simpa [z,hitProb] using parameter_lipschitz (le_refl (0:ℝ)) (ln.trans lr)
  have dr : δ≤r-l := parameter_lipschitz ln lr
  apply (factorial_envelope j dn dz).trans
  calc 2*(j:ℝ)*δ+4*(j:ℝ)^4*δ*z = (2*(j:ℝ)+4*(j:ℝ)^4*z)*δ := by ring
       _ ≤ (2*(j:ℝ)+4*(j:ℝ)^4*r)*(r-l) := by
           apply mul_le_mul _ dr dn (by have := ln.trans lr; positivity)
           gcongr

end GTAll.Clocks
