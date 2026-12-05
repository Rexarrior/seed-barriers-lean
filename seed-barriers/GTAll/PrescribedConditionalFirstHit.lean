import GTAll.PrescribedOriginalFirstHitHazard
import GTAll.ClockContinuity
import Mathlib.Probability.ConditionalProbability
namespace GTAll.Clocks
open Set MeasureTheory ProbabilityTheory

/-- The conditional probability on the original row given that no ordinary
first hit was observed by s, with the threshold label still hidden. -/
theorem original_first_hit_conditional_transition (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {s : ℝ} (sn : 0 ≤ s) :
    let E := fun u => (firstOrdinaryHit j u) ⁻¹' ({true} : Set Bool)
    let P := clockRowLaw j ν
    let F := firstHitCDF j (ν.real {1})
    0 < P.real (E s)ᶜ ∧
      (∀ t, s ≤ t → (cond P (E s)ᶜ).real (E t) = (F t-F s)/(1-F s)) ∧
      HasDerivWithinAt (fun t => (cond P (E s)ᶜ).real (E t))
        (firstHitHazard j (ν.real {1}) s) (Ici s) s := by
  intro E P F
  have em u : MeasurableSet (E u) := (first_ordinary_hit_measurable j u) (measurableSet_singleton _)
  have prob (u) (un : 0 ≤ u) : P.real (E u) = F u := by
    have h := (physical_first_hit_cdf_derivative j ν u).1 un
    rwa [map_measureReal_apply (first_ordinary_hit_measurable j u) (measurableSet_singleton _)] at h
  have surv : P.real (E s)ᶜ = 1-F s := by
    rw [measureReal_compl (em s),measureReal_univ_eq_one,prob s sn]
  have pos := (physical_first_hit_hazard_bound j (q:=ν.real {1}) measureReal_nonneg measureReal_le_one sn).1
  have price (t : ℝ) (st : s ≤ t) :
      (cond P (E s)ᶜ).real (E t) = (F t-F s)/(1-F s) := by
    have incl : E s ⊆ E t := by
      intro ω h
      simp only [E,mem_preimage,mem_singleton_iff,firstOrdinaryHit,decide_eq_true_eq] at h ⊢
      exact ⟨h.1,h.2.trans_le (ring_mono _ st)⟩
    have inter : (E s)ᶜ ∩ E t = E t \ E s := by ext ω; exact and_comm
    have h := congrArg ENNReal.toReal (cond_mul_eq_inter (em s).compl (E t) P)
    change _ = P.real ((E s)ᶜ ∩ E t) at h
    rw [ENNReal.toReal_mul] at h
    change (cond P (E s)ᶜ).real (E t) * P.real (E s)ᶜ = _ at h
    rw [surv,inter,measureReal_diff incl (em s),prob s sn,prob t (sn.trans st)] at h
    exact (eq_div_iff (ne_of_gt pos)).mpr h
  refine ⟨surv.symm ▸ pos,price,?_⟩
  have d := ((physical_first_hit_cdf_derivative j ν s).2.sub_const (F s)).div_const (1-F s)
  exact d.hasDerivWithinAt.congr_of_mem price (mem_Ici.mpr le_rfl)
end GTAll.Clocks
