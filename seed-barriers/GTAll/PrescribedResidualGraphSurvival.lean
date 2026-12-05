import GTAll.PrescribedResidualTerminalSplit
namespace GTAll.Prescribed
open GTAll.ClockQueue
open Filter Real Finset MeasureTheory GTAll.Endpoints GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts

private theorem residual_mass_difference_le_union {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsFiniteMeasure P] (A B : Set Z) :
    |P.real A-P.real B|≤P.real ((A \ B) ∪ (B \ A)) := by
  classical
  let D := (A \ B) ∪ (B \ A)
  have inclA : A⊆B∪D := fun z hz => by
    by_cases h : z∈B
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hz,h⟩)
  have inclB : B⊆A∪D := fun z hz => by
    by_cases h : z∈A
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hz,h⟩)
  have first := (measureReal_mono (μ:=P) inclA).trans (measureReal_union_le _ _)
  have second := (measureReal_mono (μ:=P) inclB).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith only [second],by linarith only [first]⟩

/-- Error for the probability on the actual labelled simple graph versus
survival past the cut on the same simple matching, up to and including the rounded residual target. The total simplicity
probability and its strict positivity are derived on that degree list. -/
theorem residual_graph_ignition_vs_survival (C β : ℝ) (βn : 0≤β) (βu : β<1) :
    ∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
    (endCount k:ℝ)=n*d → d^2≤n → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → (∀ i,0<j i) →
    ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ν : Measure ℕ),[IsProbabilityMeasure ν] → ∀ (a : Fin (n+1)) (target : ℕ) (h ε : ℝ),
      0≤h → hitProb h≤1/d^2 → ν.real {0}=0 → ν.real {1}≤1/d → 0<a.val → 0<ε →
      (a.val:ℝ)+earlyCoefficient 1 1*((n:ℝ)/d^2)<target →
    let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
    let P := inputLaw j (fun _ => ν) a.val ha
    let U := clockTime β
    let η := (∑ i,((marksLaw (j i) U).prod ν).real {v | v.1<v.2})/n
    target≤⌈(n:ℝ)-n*η-n*ε⌉₊ →
    let S := completedSimpleEvent idx
    let E := passedPhysicalHorizon idx h
    |prescribedIgnition j (fun _ => ν) idx target a - P.real (E ∩ S)/P.real S| ≤
      P.real ((E \ passedPhysicalHorizon idx U) ∩ S)/P.real S + exp (96*d^2-n/d^2) + 2*exp (96*d^2-2*n*ε^2) := by
  filter_upwards [original_initial_mass C,residual_terminal_event_split C β βn βu] with d initial split
  intro n k _ _ j idx total pop env jp _ _ _ _ _ _ ν inst a target h ε hn cut zero thin ap ep room ha P U δ large S E
  letI (v : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν) v) := inst
  letI : IsProbabilityMeasure P := input_probability j (fun _ => ν) a.val ha
  let own := fun e => (idx e).1
  let hit := {z : ClockInput j | ∃ g : DegreeGraphs own,
    pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val ∧
    target≤(graphTerminal g.val z.1.2 z.1.1).card}
  obtain ⟨den,num⟩ := simple_matching_ignition_probability j idx (fun _ => ν) a target
  have positive := (exp_pos _).trans_le (initial (endCount k) n k (endCount_eq k) total pop j idx env)
  have denpos : 0<P.real S := den.symm ▸ positive
  have ident : P.real hit/P.real S=prescribedIgnition j (fun _ => ν) idx target a := by
    change P.real hit=GTAll.GraphPorts.mass own k*prescribedIgnition j (fun _ => ν) idx target a at num
    rw [num,den,mul_div_cancel_left₀ _ positive.ne']
  have trunc : E \ passedPhysicalHorizon idx U = {z | h<stopped idx z ∧ stopped idx z≤U} := by
    ext z
    simp only [E,passedPhysicalHorizon,Set.mem_diff,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount k))),not_lt]
  rw [←ident,←sub_div,abs_div,abs_of_pos denpos,trunc]
  apply (div_le_div_of_nonneg_right (residual_mass_difference_le_union P hit (E ∩ S)) denpos.le).trans
  exact split n k j idx total pop env jp ν a target h ε hn cut zero thin ap ep room large
end GTAll.Prescribed
