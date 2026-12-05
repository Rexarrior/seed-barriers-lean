import GTAll.QuenchedPrefixObservation
import GTAll.AnnealedPermutationBudgets
import Mathlib.Probability.Kernel.CondDistrib
namespace GTAll.ERCenter
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Quenched GTAll.Marks GTAll.SeedCoupling
open scoped Classical

/-- Markov's inequality for an arbitrary original terminal event conditional
on observing X. The right side is its actual joint probability. -/
theorem observed_conditional_event_price {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → O) (Y : Ω → ℕ)
    (xm : Measurable X) (ym : Measurable Y) (s : Set ℕ) (ε : ℝ) :
    ε*P.real {z | ε≤(condDistrib Y X P (X z)).real s}≤P.real (Y ⁻¹' s) := by
  have sm := s.to_countable.measurableSet
  let f (z : Ω) := (condDistrib Y X P (X z)).real s
  have avg : (∫ z,f z ∂P)=P.real (Y ⁻¹' s) := by
    have both := setLIntegral_preimage_condDistrib (μ:=P) xm ym.aemeasurable sm MeasurableSet.univ
    simp only [preimage_univ,Measure.restrict_univ,univ_inter] at both
    change (∫ z,(condDistrib Y X P (X z) s).toReal ∂P)=_
    have measurable : Measurable (fun z => condDistrib Y X P (X z) s) := (Kernel.measurable_coe (condDistrib Y X P) sm).comp xm
    exact (integral_toReal measurable.aemeasurable (.of_forall fun _ => measure_lt_top _ _)).trans (congrArg ENNReal.toReal both)
  exact (mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=f) (.of_forall fun _ => measureReal_nonneg)
    (integrable_toReal_condDistrib xm.aemeasurable sm) ε).trans_eq avg

/-- Original threshold and edge observation with its own arbitrary integer
budget. Select one prefix of the same ordering inside the annealed union,
then bound the chance of a large frozen late-band probability. -/
theorem observed_adaptive_prefix_late_band (c q₀ L₀ κ : ℝ) (cp : 0<c) (qp : 0<q₀) (κp : 0<κ)
    (kq : κ<q₀) (large : 1+16*c/q₀<L₀/2) :
    ∃ b>0,∀ᶠ d : ℝ in atTop,∀ (n : ℕ),d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q₀≤ν.real {2} → μ.real {true}=d/n →
    ∀ [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))],
    ∀ (k : PrefixObservation n → Fin (n+1)) (ε : ℝ),
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let env := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let P := U.prod env
    let obs (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
    let size (z : Equiv.Perm (Fin n) × ReferenceInput n) :=
      (closure (graph z.2.2) z.2.1 (imageSet (prefixTemplate (k (obs z))) z.1)).card
    let gap := Ico ⌊L₀*n/d^3⌋₊ ⌈κ*n⌉₊
    ε*env.real {x | ε≤(condDistrib size obs P (prefixObservation x)).real gap}≤
      2*((n:ℝ)+1)^2*exp (-(b*n/d^5)) := by
  obtain ⟨b,bp,late⟩ := original_all_prefixes_late_band c q₀ L₀ κ cp qp κp kq large
  refine ⟨b,bp,?_⟩
  filter_upwards [late] with d bound
  intro n n5 ν μ _ _ zero one two rate _ _ k ε U env P obs size gap
  let E := {x | ε≤(condDistrib size obs P (prefixObservation x)).real gap}
  have rect : P.real {z | ε≤(condDistrib size obs P (obs z)).real gap}=env.real E := by
    have eq : {z | ε≤(condDistrib size obs P (obs z)).real gap}=univ ×ˢ E := by
      ext z; exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
    rw [eq]
    change (U.prod env).real (univ ×ˢ E)=env.real E
    rw [measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
  have markov := observed_conditional_event_price P obs size (measurable_of_countable _) (measurable_of_countable _) gap ε
  rw [rect] at markov
  apply markov.trans
  apply (measureReal_mono (μ:=P) ?_).trans (bound n n5 ν μ zero one two rate)
  intro z hz
  exact ⟨k (obs z),hz⟩
end GTAll.ERCenter
