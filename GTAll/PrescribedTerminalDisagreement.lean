import GTAll.PrescribedEmptySeedStop
import GTAll.PrescribedTerminalEventSplit
namespace GTAll.Prescribed
open Set MeasureTheory GTAll.ClockMargins GTAll.ClockQueue GTAll.Clocks GTAll.GraphPorts

/-- Event used in (pw-equivalence) on the same matching on which the
physical horizon is observed. Completion, actual graph, thresholds and
seeds are shared by the two sides of the symmetric difference. -/
noncomputable def terminalDisagreement {n k : ℕ} {j : Fin n → ℕ} (idx : Fin (endCount k) ≃ (Σ i,Fin (j i)))
    (h : ℝ) (target : ℕ) : Set (ClockInput j) := by
  classical
  exact if enough : Nonempty (Fin (endCount k)) then
    letI : Nonempty (Fin (endCount k)) := enough
    let own := fun e => (idx e).1
    let hit := {z : ClockInput j | ∃ g : DegreeGraphs own,
      pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val ∧
        target≤(graphTerminal g.val z.1.2 z.1.1).card}
    let live := passedPhysicalHorizon idx h ∩ completedSimpleEvent idx
    (hit \ live) ∪ (live \ hit)
  else ∅

/-- Both events in the comparison are empty almost surely at a zero
budget whenever the target is positive and the horizon is nonnegative. -/
theorem zero_seed_terminal_disagreement {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (zero : ν.real {0}=0) {h : ℝ} (hn : 0≤h) {target : ℕ} (tp : 0<target) :
    (inputLaw j (fun _ => ν) 0 (Nat.zero_le _)).real (terminalDisagreement idx h target)=0 := by
  classical
  apply (measureReal_eq_zero_iff).mpr
  apply compl_mem_ae_iff.mp
  filter_upwards [empty_seed_physical_support j ν zero,original_empty_seed_stops j idx ν zero] with z valid stoppedZero
  intro ev
  simp only [terminalDisagreement,dif_pos (inferInstance : Nonempty (Fin (endCount k)))] at ev
  rcases ev with ⟨⟨g,_,hit⟩,_⟩|⟨⟨live,_⟩,_⟩
  · have fixed : GTAll.step g.val z.1.2 ∅=∅ := by
      ext v
      simp [GTAll.step,Nat.ne_of_gt (valid.2 v)]
    have empty : graphTerminal g.val z.1.2 z.1.1=∅ := by
      rw [valid.1]
      exact Finset.subset_empty.mp ((GTAll.closure_least g.val z.1.2 ∅).2.2 ∅ (by simp) fixed)
    rw [empty,Finset.card_empty] at hit
    omega
  · have lt : h<stopped idx z := by
      simpa only [passedPhysicalHorizon,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount k)))] using live
    exact (not_lt_of_ge hn) (lt.trans_eq stoppedZero)
end GTAll.Prescribed
