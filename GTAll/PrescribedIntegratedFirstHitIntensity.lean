import GTAll.PrescribedFirstHitHistory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace GTAll.Clocks
open Set MeasureTheory Real

/-- Expected arrivals on a time interval against every event observed at
its start. The intensity uses survival in the actual clock row; the
observing sigma algebra contains the complete past of its hit indicator. -/
theorem physical_first_hit_integrated_intensity (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {s t : ℝ} (sn : 0≤s) (st : s≤t) (A : Set ((Fin j → ℝ) × ℕ))
    (hA : MeasurableSet[firstHitHistory j s] A) :
    let P := clockRowLaw j ν
    let q := ν.real {1}
    P.real (A ∩ (rowHit j t \ rowHit j s)) =
      ∫ u in s..t,P.real (A ∩ (rowHit j u)ᶜ)*firstHitHazard j q u := by
  intro P q
  have em u : MeasurableSet (rowHit j u) := (first_ordinary_hit_measurable j u) (measurableSet_singleton _)
  have incl (u v : ℝ) (le : u≤v) : rowHit j u⊆rowHit j v := by
    intro w h
    simp only [rowHit,mem_preimage,mem_singleton_iff,firstOrdinaryHit,decide_eq_true_eq] at h ⊢
    exact ⟨h.1,h.2.trans_le (ring_mono _ le)⟩
  have prob (u : ℝ) (un : 0≤u) : P.real (rowHit j u)=firstHitCDF j q u := by
    have h := (physical_first_hit_cdf_derivative j ν u).1 un
    rwa [map_measureReal_apply (first_ordinary_hit_measurable j u) (measurableSet_singleton _)] at h
  have dens : Continuous (firstHitDensity j q) := by unfold firstHitDensity; fun_prop
  have deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=s) (b:=t) (f:=firstHitCDF j q) (f':=firstHitDensity j q)
    (fun u _ => (physical_first_hit_cdf_derivative j ν u).2) (dens.intervalIntegrable ..)
  rcases first_hit_history_atom j s A hA with all | none
  · rw [inter_eq_right.mpr (show rowHit j t \ rowHit j s⊆A from fun _ hx => all hx.2),
      measureReal_diff (incl s t st) (em s),prob t (sn.trans st),prob s sn,←deriv]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le st] at hu
    have subset := (compl_subset_compl.mpr (incl s u hu.1)).trans all
    have den := (physical_first_hit_hazard_bound j (q:=q) measureReal_nonneg measureReal_le_one (sn.trans hu.1)).1
    change firstHitDensity j q u = P.real (A ∩ (rowHit j u)ᶜ) * firstHitHazard j q u
    rw [inter_eq_right.mpr subset,measureReal_compl (em u),measureReal_univ_eq_one,prob u (sn.trans hu.1),firstHitHazard]
    field_simp [den.ne']
  · have zero : A ∩ (rowHit j t \ rowHit j s)=∅ := Set.eq_empty_iff_forall_not_mem.mpr
      (fun _ h => Set.disjoint_left.mp none h.2.2 h.1)
    rw [zero,measureReal_empty]
    calc (0:ℝ) = ∫ u in s..t,(0:ℝ) := by simp
         _ = _ := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le st] at hu
          have disj := none.mono_left (compl_subset_compl.mpr (incl s u hu.1))
          change 0 = P.real (A ∩ (rowHit j u)ᶜ) * firstHitHazard j q u
          rw [disj.symm.inter_eq,measureReal_empty,zero_mul]
end GTAll.Clocks
