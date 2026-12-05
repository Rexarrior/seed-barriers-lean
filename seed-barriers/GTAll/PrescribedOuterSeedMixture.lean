import GTAll.PrescribedWindowOriginalSeedMixture

namespace GTAll.Clocks
open MeasureTheory Finset Set GTAll.ClockMargins
open Classical
local instance outerSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance outerSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Exact finite mixture even for arbitrary sections tested by outer
probability. Slicing is along measurable seed cells, so these cells split
the outer measure additively before any completion of the time event. -/
theorem finite_outer_section_probability {I Ω : Type*} [Fintype I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [MeasurableSpace Ω] (σ : Measure I) [IsProbabilityMeasure σ]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (E : I → Set Ω) :
    (σ.prod Q).real {z | z.2∈E z.1}=∑ i,σ.real {i}*Q.real (E i) := by
  classical
  let P := σ.prod Q
  let event (s : Finset I) := {z : I×Ω | z.1∈s ∧ z.2∈E z.1}
  have slice (s : Finset I) : P.real (event s)=∑ i∈s,σ.real {i}*Q.real (E i) := by
    induction s using Finset.induction_on with
    | empty => simp [event]
    | @insert i s fresh ih =>
      let t := {z : I×Ω | z.1=i}
      have mt : MeasurableSet t := (measurableSet_singleton i).preimage measurable_fst
      have one : event (insert i s)∩t=({i} : Set I) ×ˢ E i := by
        ext ⟨u,w⟩
        by_cases eq : u=i <;> simp [event,t,eq]
      have rest : event (insert i s)\t=event s := by
        ext ⟨u,w⟩
        by_cases eq : u=i <;> simp [event,t,eq,fresh]
      have paid := measureReal_inter_add_diff (μ:=P) (s:=event (insert i s)) mt
      rw [one,rest,ih] at paid
      simpa only [P,measureReal_prod_prod,sum_insert fresh] using paid.symm
  simpa only [event,Finset.mem_univ,true_and] using slice univ

/-- This inverse reorders the same physical seed, thresholds and clocks.
It allows the finite outer-measure identity to apply directly to stopped
field extrema without a separate Borel assumption for the extrema. -/
theorem original_clock_seed_outer_mixture {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (a : ℕ) (ha : a≤Fintype.card (Fin n)) (E : Finset (Fin n) → Set (∀ i,(Fin (j i) → ℝ) × ℕ)) :
    let P := inputLaw j (fun _ => ν) a ha
    let Q := Measure.pi (fun i => clockRowLaw (j i) ν)
    P.real {z | (fun i => (z.2 i,z.1.2 i))∈E z.1.1}=
      ∑ S : Finset (Fin n),(seeds a ha).real {S}*Q.real (E S) := by
  intro P Q
  let e : ClockInput j ≃ᵐ (Finset (Fin n) × (∀ i,(Fin (j i) → ℝ)×ℕ)) :=
    { toFun := fun z => (z.1.1,fun i => (z.2 i,z.1.2 i))
      invFun := fun z => ((z.1,fun i => (z.2 i).2),fun i => (z.2 i).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (original_seed_row_coordinates j ν a ha).measurable
      measurable_invFun := (measurable_fst.prodMk (measurable_pi_lambda _ (fun i =>
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))).prodMk
        (measurable_pi_lambda _ (fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))) }
  let A := {z : Finset (Fin n) × (∀ i,(Fin (j i) → ℝ)×ℕ) | z.2∈E z.1}
  have law : P.map e=(seeds a ha).prod Q := (original_seed_row_coordinates j ν a ha).map_eq
  have raw : P.real (e ⁻¹' A)=((seeds a ha).prod Q).real A := by
    rw [←law,measureReal_def,measureReal_def,e.measurableEmbedding.map_apply]
  exact raw.trans (finite_outer_section_probability (seeds a ha) Q E)
end GTAll.Clocks
