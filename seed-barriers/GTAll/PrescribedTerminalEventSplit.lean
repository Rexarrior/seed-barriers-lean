import GTAll.PrescribedEarlyTerminalError
import GTAll.PrescribedEndpointIgnitionError

namespace GTAll.Prescribed
open GTAll.ClockQueue
open Finset MeasureTheory Filter Real GTAll.ClockMargins GTAll.Endpoints GTAll.Clocks GTAll.GraphPorts

/-- Finite, two-sided comparison between the actual macroscopic closure
and the actual comparison-time survival flag on the simple matching.
The only remaining process probability on the right is a genuine late stop
of that same matching between h and the accessible endpoint. -/
theorem physical_terminal_event_split (C β : ℝ) (βn : 0≤β) (βu : β<1) :
    ∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
    (endCount k:ℝ)=n*d → d^2≤n → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → (∀ i,0<j i) →
    ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ν : Measure ℕ),[IsProbabilityMeasure ν] → ∀ (a : Fin (n+1)) (target : ℕ) (h ε : ℝ),
      0≤h → hitProb h≤1/d^2 → ν.real {0}=0 → ν.real {1}≤1/d → 0<a.val → 0<ε →
      (a.val:ℝ)+earlyCoefficient 1 1*((n:ℝ)/d^2)<target →
    let own := fun e => (idx e).1
    let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
    let P := inputLaw j (fun _ => ν) a.val ha
    let U := clockTime β
    let δ := (∑ i,(marksLaw (j i) U).real {v | v<2})/n
    (target:ℝ)≤n*ν.real {2}*(1-δ)-n*ε →
    let S := completedSimpleEvent idx
    let E := passedPhysicalHorizon idx h
    let hit := {z : ClockInput j | ∃ g : DegreeGraphs own,
      pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val ∧
        target≤(graphTerminal g.val z.1.2 z.1.1).card}
    let late := {z : ClockInput j | h<stopped idx z ∧ stopped idx z≤U} ∩ S
    P.real ((hit \ (E ∩ S)) ∪ ((E ∩ S) \ hit))/P.real S ≤
      P.real late/P.real S + exp (96*d^2-n/d^2) + 2*exp (96*d^2-2*n*ε^2) := by
  filter_upwards [early_terminal_error_given_simple C,endpoint_ignition_error_given_simple C β βn βu] with d before after
  intro n k _ _ j idx mass pop envelope jp _ _ _ _ _ _ ν _ a target h ε hn hcut zero thin ap ep early own ha P U δ room S E hit late
  letI (v : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν) v) := inferInstanceAs (IsProbabilityMeasure ν)
  letI : IsProbabilityMeasure P := input_probability j (fun _ => ν) a.val ha
  let fits (z : ClockInput j) (g : DegreeGraphs own) :=
    pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val
  let smallStop := {z : ClockInput j | stopped idx z≤h ∧ z∈hit}
  let smallEnd := {z : ClockInput j | U<stopped idx z ∧ ∃ g : DegreeGraphs own,
    fits z g ∧ (graphTerminal g.val z.1.2 z.1.1).card<target}
  have B : P.real smallStop/P.real S≤exp (96*d^2-n/d^2) :=
    before n k j idx mass pop envelope jp (fun _ => ν) a target h hn hcut (fun _ => zero) (fun _ => thin) ap early
  have A : P.real smallEnd/P.real S≤2*exp (96*d^2-2*n*ε^2) :=
    after n k j idx mass pop envelope jp ν a target ε ap ep room
  have observed (z : ClockInput j) : z∈E ↔ h<stopped idx z := by
    simp only [E,passedPhysicalHorizon,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount k)))]
  have split : (hit \ (E ∩ S)) ∪ ((E ∩ S) \ hit) ⊆ (late ∪ smallStop) ∪ smallEnd := by
    intro z hz
    rcases hz with ⟨pass,miss⟩|⟨⟨live,sim⟩,miss⟩
    · obtain ⟨g,fg,big⟩ := pass
      have simple := (completed_simple_iff_fits idx z).mpr ⟨g,fg⟩
      have delay : ¬h<stopped idx z := fun c => miss ⟨(observed z).mpr c,simple⟩
      exact Or.inl (Or.inr ⟨le_of_not_gt delay,g,fg,big⟩)
    · by_cases earlyEnd : stopped idx z≤U
      · exact Or.inl (Or.inl ⟨⟨(observed z).mp live,earlyEnd⟩,sim⟩)
      · obtain ⟨g,fg⟩ := (completed_simple_iff_fits idx z).mp sim
        have low : ¬target≤(graphTerminal g.val z.1.2 z.1.1).card := fun yes => miss ⟨g,fg,yes⟩
        exact Or.inr ⟨lt_of_not_ge earlyEnd,g,fg,lt_of_not_ge low⟩
  have pay := (measureReal_mono (μ:=P) split).trans
    ((measureReal_union_le (late ∪ smallStop) smallEnd).trans (add_le_add_right (measureReal_union_le late smallStop) _))
  have norm := div_le_div_of_nonneg_right pay (measureReal_nonneg : 0≤P.real S)
  rw [add_div,add_div] at norm
  linarith only [norm,A,B]
end GTAll.Prescribed
