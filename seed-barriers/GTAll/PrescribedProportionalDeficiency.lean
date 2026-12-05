import GTAll.ProportionalEndpointModels
import GTAll.PrescribedWindowEndpointMeans
namespace GTAll.Prescribed
open Filter Topology Real Finset MeasureTheory GTAll.Endpoints GTAll.Clocks GTAll.ClockMargins GTAll.Marks

noncomputable def binomialDeficiency {n : ℕ} (j : Fin n → ℕ) (β : ℝ) (ν : Measure ℕ) :=
  (∑ i,((marksLaw (j i) (clockTime β)).prod ν).real {z | z.1<z.2})/n

/-- The printed sufficient condition for vanishing residual deficiency
with unbounded positive thresholds and the actual degree-specific binomials. -/
theorem proportional_tail_controls_physical_deficiency (C ρ β : ℝ) (rp : 0<ρ) (gap : ρ<β) (bu : β<1)
    (d : ℕ → ℝ) (j : ∀ n,Fin n → ℕ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (dg : Tendsto d atTop atTop) (band : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n)) :
    let tail n := (ν n).real {r : ℕ | ρ*d n<(r:ℝ)}
    (∀ᶠ n in atTop,binomialDeficiency (j n) β (ν n)≤tail n+exp (-((β-ρ)^2*d n/(16*β)))) ∧
    (Tendsto tail atTop (𝓝 0) → Tendsto (fun n => binomialDeficiency (j n) β (ν n)) atTop (𝓝 0)) := by
  intro tail
  let μ := lifetime.map (expired (clockTime β))
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_map (expired_measurable _).aemeasurable
  have rate : μ.real {true}=β := (clock_beta_parameter (rp.trans gap).le bu).2
  have cost : ∀ᶠ n in atTop,binomialDeficiency (j n) β (ν n)≤tail n+exp (-((β-ρ)^2*d n/(16*β))) := by
    filter_upwards [dg.eventually (proportional_endpoint_both_models rp gap C),band,eventually_gt_atTop (0:ℕ)] with n price degree np
    have paid := (price n np (fun _ => ν n) μ).2 rate (j n) degree
    have swap (i : Fin n) : ((marksLaw (j n i) (clockTime β)).prod (ν n)).real {z | z.1<z.2}=
        ((ν n).prod (binomLaw (Fin (j n i)) μ)).real {z | z.2<z.1} := by
      let B := binomLaw (Fin (j n i)) μ
      haveI : IsProbabilityMeasure B := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
      have mp : MeasurePreserving Prod.swap (B.prod (ν n)) ((ν n).prod B) := Measure.measurePreserving_swap
      exact congrArg ENNReal.toReal (mp.measure_preimage (s:={z : ℕ×ℕ | z.2<z.1}) (Set.to_countable _).measurableSet.nullMeasurableSet)
    unfold binomialDeficiency
    simp_rw [swap]
    have nz : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr np.ne'
    simpa only [tail,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ nz] using paid
  refine ⟨cost,fun ht => ?_⟩
  have bp := rp.trans gap
  have coeff : 0<(β-ρ)^2/(16*β) := div_pos (sq_pos_of_pos (sub_pos.mpr gap)) (by positivity)
  have growth := (tendsto_const_mul_atTop_of_pos coeff).mpr dg
  have decay := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp growth)
  have res := ht.add decay
  rw [add_zero] at res
  apply squeeze_zero' (.of_forall fun n => div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _))
    cost
  refine res.congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  ring_nf
end GTAll.Prescribed
