import GTAll.FirstHitActualPredictableBracket
import GTAll.ClockDistinct
namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Set Finset Filter Topology Real
open Classical

noncomputable def strictHitCount (j : ℕ) (u : ℝ) (z : (Fin j → ℝ) × ℕ) :=
  if z.2=1 ∧ ∃ i,z.1 i<u then (1:ℝ) else 0

theorem first_hit_left_value (j : ℕ) (t : NNReal) (z : (Fin j → ℝ) × ℕ) :
    (∀ᶠ s : NNReal in 𝓝[<] t,rowHitCount j s z=strictHitCount j t z) ∧
    ((rowHitCount j t z-strictHitCount j t z)=0 ∨
      (rowHitCount j t z-strictHitCount j t z=1 ∧ ∃ a,z.1 a=t)) := by
  have repr (s : ℝ) : rowHitCount j s z=if z.2=1 ∧ ∃ i,z.1 i≤s then 1 else 0 := by
    simp only [rowHitCount,Set.indicator_apply,first_hit_event_iff]
  by_cases before : z.2=1 ∧ ∃ a,z.1 a<t
  · obtain ⟨lab,a,hit⟩ := before
    have near : ∀ᶠ s : NNReal in 𝓝[<] t,z.1 a<(s:ℝ) :=
      (NNReal.continuous_coe.continuousAt.tendsto.eventually (lt_mem_nhds hit)).filter_mono nhdsWithin_le_nhds
    refine ⟨near.mono (fun s hs => ?_),Or.inl ?_⟩
    · simp [repr,strictHitCount,lab,show ∃ i,z.1 i≤(s:ℝ) from ⟨a,hs.le⟩,show ∃ i,z.1 i<t from ⟨a,hit⟩]
    · simp [repr,strictHitCount,lab,show ∃ i,z.1 i≤(t:ℝ) from ⟨a,hit.le⟩,show ∃ i,z.1 i<t from ⟨a,hit⟩]
  · refine ⟨?_,?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have no : ¬(z.2=1 ∧ ∃ a,z.1 a≤s) := fun ⟨l,a,le⟩ => before ⟨l,a,le.trans_lt (show (s:ℝ)<t from hs)⟩
      simp [repr,strictHitCount,before,no]
    · by_cases hit : z.2=1 ∧ ∃ i,z.1 i≤t
      · obtain ⟨a,le⟩ := hit.2
        exact Or.inr ⟨by rw [repr,if_pos hit,strictHitCount,if_neg before];norm_num,a,le_antisymm le (le_of_not_gt fun lt => before ⟨hit.1,a,lt⟩)⟩
      · exact Or.inl (by simp [repr,strictHitCount,before,hit])

/-- Two clocks attached to distinct rows of the original hidden-label array
almost surely never agree, simultaneously over every pair of ports. -/
theorem no_simultaneous_row_times {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ w ∂Measure.pi (fun i => clockRowLaw (j i) ν),∀ i k : Fin n,i≠k →
      ∀ a : Fin (j i),∀ b : Fin (j k),(w i).1 a≠(w k).1 b := by
  let μ := fun i => clockRowLaw (j i) ν
  let P := Measure.pi μ
  have proj i := coordinate_law μ i
  have ind : iIndepFun (fun i : Fin n => Function.eval i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (proj i).aemeasurable)).mpr
    simp only [fun i => (proj i).map_eq];exact Measure.map_id
  let obs := fun (i : Fin n) (a : Fin (j i)) (z : (Fin (j i) → ℝ) × ℕ) => z.1 a
  have row i (a : Fin (j i)) : MeasurePreserving (obs i a) (μ i) lifetime := by
    have fst : MeasurePreserving Prod.fst (μ i) (Measure.pi fun _ : Fin (j i) => lifetime) := ⟨measurable_fst,by simp [μ,clockRowLaw]⟩
    exact (coordinate_law (fun _ : Fin (j i) => lifetime) a).comp fst
  have two (i k : Fin n) (ne : i≠k) (a : Fin (j i)) (b : Fin (j k)) :
      ∀ᵐ w ∂P,(w i).1 a≠(w k).1 b := by
    let X := fun w : ∀ i,(Fin (j i) → ℝ) × ℕ => (w i).1 a
    let Y := fun w : ∀ i,(Fin (j i) → ℝ) × ℕ => (w k).1 b
    have xp : MeasurePreserving X P lifetime := (row i a).comp (proj i)
    have yp : MeasurePreserving Y P lifetime := (row k b).comp (proj k)
    have xy : IndepFun X Y P := (ind.indepFun ne).comp (row i a).measurable (row k b).measurable
    have law := (indepFun_iff_map_prod_eq_prod_map_map xp.aemeasurable yp.aemeasurable).mp xy
    rw [xp.map_eq,yp.map_eq] at law
    let D := {v : ℝ × ℝ | v.1=v.2}
    have dm : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have nul : (lifetime.prod lifetime) D=0 := by
      rw [Measure.prod_apply dm]
      have sec (x : ℝ) : Prod.mk x ⁻¹' D={x} := by ext y;simp [D,eq_comm]
      simp_rw [sec,lifetime_singleton];simp
    rw [ae_iff]
    simp only [not_not]
    change P ((fun w => (X w,Y w)) ⁻¹' D)=0
    rw [←Measure.map_apply (xp.measurable.prodMk yp.measurable) dm,law,nul]
  apply ae_all_iff.mpr;intro i
  apply ae_all_iff.mpr;intro k
  by_cases ne : i≠k
  · exact (ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => two i k ne a b))).mono fun _ good _ => good
  · exact .of_forall fun _ h => (ne h).elim
end GTAll.Clocks
