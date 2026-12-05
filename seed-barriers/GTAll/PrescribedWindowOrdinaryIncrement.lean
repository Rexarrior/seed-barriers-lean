import GTAll.PrescribedWindowClockRanks
import GTAll.ClockContinuity

namespace GTAll.Clocks
open MeasureTheory Real Set

/-- Original ordinary loss is j exactly when the row has threshold one and
at least one original stub clock has rung. -/
noncomputable def ordinaryLoss (j : ℕ) (u : ℝ) (ω : (Fin j → ℝ) × ℕ) : ℝ :=
  if firstOrdinaryHit j u ω then j else 0

/-- Exact squared increment and the Lipschitz cost before applying the
continuum maximal inequality in eq:pw-loss. -/
theorem ordinary_increment_second_moment (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {l r : ℝ} (ln : 0≤l) (lr : l≤r) :
    let P := clockRowLaw j ν
    let A := ordinaryLoss j
    (∫ ω,(A r ω-A l ω)^2 ∂P) =
      (j:ℝ)^2*ν.real {1}*(exp (-(j:ℝ)*l)-exp (-(j:ℝ)*r)) ∧
    (∫ ω,(A r ω-A l ω)^2 ∂P) ≤ ν.real {1}*(j:ℝ)^3*(r-l) := by
  classical
  intro P A
  let E (u : ℝ) := (firstOrdinaryHit j u) ⁻¹' ({true}:Set Bool)
  have em u : MeasurableSet (E u) := (first_ordinary_hit_measurable j u) (measurableSet_singleton _)
  have subset : E l⊆E r := by
    intro ω h
    simp only [E,mem_preimage,mem_singleton_iff,firstOrdinaryHit,decide_eq_true_eq] at h ⊢
    exact ⟨h.1,h.2.trans_le (ring_mono _ lr)⟩
  have price u (un : 0≤u) : P.real (E u)=ν.real {1}*(1-exp (-(j:ℝ)*u)) := by
    have id := first_ordinary_hit_mass j un ν
    rw [map_measureReal_apply (first_ordinary_hit_measurable _ _) (measurableSet_singleton _)] at id
    have expPow : (1-hitProb u)^j=exp (-(j:ℝ)*u) := by
      rw [hitProb,sub_sub_cancel,←exp_nat_mul]; congr 1; ring
    simpa only [expPow] using id
  have point (ω) : (A r ω-A l ω)^2=(E r \ E l).indicator (fun _ => (j:ℝ)^2) ω := by
    by_cases hl : ω∈E l
    · have hr := subset hl
      simp only [E,mem_preimage,mem_singleton_iff] at hl hr
      simp [A,ordinaryLoss,hl,hr,E,Set.indicator_apply]
    · by_cases hr : ω∈E r <;> simp only [E,mem_preimage,mem_singleton_iff] at hl hr <;>
        simp [A,ordinaryLoss,hl,hr,E,Set.indicator_apply]
  have eq : (∫ ω,(A r ω-A l ω)^2 ∂P)=(j:ℝ)^2*ν.real {1}*(exp (-(j:ℝ)*l)-exp (-(j:ℝ)*r)) := by
    simp_rw [point]
    rw [integral_indicator ((em r).diff (em l)),setIntegral_const,smul_eq_mul,
      measureReal_diff subset (em l),price l ln,price r (ln.trans lr)]
    ring
  refine ⟨eq,?_⟩
  have nn : 0≤(j:ℝ)*(r-l) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr lr)
  have jl : exp (-(j:ℝ)*l)≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ln)
  have dt : 0≤1-exp (-((j:ℝ)*(r-l))) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr nn))
  have step := Real.add_one_le_exp (-((j:ℝ)*(r-l)))
  have split : exp (-(j:ℝ)*r)=exp (-(j:ℝ)*l)*exp (-((j:ℝ)*(r-l))) := by
    rw [←exp_add]; congr 1; ring
  rw [eq,split]
  have bd := (mul_le_of_le_one_left dt jl).trans (show 1-exp (-((j:ℝ)*(r-l)))≤(j:ℝ)*(r-l) by linarith only [step])
  have pay := mul_le_mul_of_nonneg_left bd (mul_nonneg (sq_nonneg (j:ℝ)) (measureReal_nonneg (μ:=ν) (s:={1})))
  linarith only [pay]

end GTAll.Clocks
