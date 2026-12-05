import GTAll.PrescribedResidualTerminalSplit
import GTAll.PrescribedTerminalDisagreement
import GTAll.PrescribedEndpointTarget
namespace GTAll.Prescribed
open Filter Topology Real Finset MeasureTheory Set GTAll.ClockMargins GTAll.Clocks GTAll.GraphPorts GTAll.Endpoints

/-- Finite actual symmetric-difference price, using explicit small-horizon
conditions that hold in both windows. The estimate includes empty seeds. -/
theorem paid_residual_terminal_disagreement (C β : ℝ) (βn : 0≤β) (βu : β<1) :
    ∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
    (endCount k:ℝ)=n*d → d^2≤n → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → (∀ i,0<j i) →
    ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ν : Measure ℕ),[IsProbabilityMeasure ν] → ∀ (a : Fin (n+1)) (target : ℕ) (κ h ε : ℝ),
      0<(n:ℝ) → 0<d → 0<κ → 0≤h → d^2*h≤1 → (a.val:ℝ)≤n*h →
      ν.real {0}=0 → ν.real {1}≤1/d → 0<ε → (1+earlyCoefficient 1 1)/κ<d^2 →
    ⌈κ*n⌉₊≤target →
    let U := clockTime β
    let η := (∑ i,((marksLaw (j i) U).prod ν).real {v | v.1<v.2})/n
    target≤⌈(n:ℝ)-n*η-n*ε⌉₊ →
    let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
    let P := inputLaw j (fun _ => ν) a.val ha
    let S := completedSimpleEvent idx
    P.real (terminalDisagreement idx h target)/P.real S≤
      P.real ((passedPhysicalHorizon idx h \ passedPhysicalHorizon idx U) ∩ S)/P.real S+
      exp (96*d^2-n/d^2)+2*exp (96*d^2-2*n*ε^2) := by
  filter_upwards [residual_terminal_event_split C β βn βu] with d pr
  intro n k _ _ j idx mass pop env jp _ _ _ _ _ _ ν _ a target κ h ε np dp κp hn small budget zero ones ep scale lower U η room ha P S
  by_cases ap : 0<a.val
  · have rsmall : h≤1/d^2 := (le_div_iff₀ (sq_pos_of_pos dp)).mpr (by rw [mul_comm]; exact small)
    have lips := parameter_lipschitz (le_refl (0:ℝ)) hn
    have thin : hitProb h≤1/d^2 :=
      (show hitProb h≤h by simpa only [show hitProb 0=0 by simp [hitProb],sub_zero] using lips).trans rsmall
    have cap := budget.trans (mul_le_mul_of_nonneg_left rsmall np.le)
    have base : 1+earlyCoefficient 1 1<κ*d^2 := by linarith only [(div_lt_iff₀ κp).mp scale]
    have rate := (div_lt_iff₀ (sq_pos_of_pos dp)).mpr base
    have early : (a.val:ℝ)+earlyCoefficient 1 1*((n:ℝ)/d^2)<(target:ℝ) := by
      apply lt_of_lt_of_le _ ((Nat.le_ceil _).trans (Nat.cast_le.mpr lower))
      calc (a.val:ℝ)+earlyCoefficient 1 1*((n:ℝ)/d^2) ≤ n*(1/d^2)+earlyCoefficient 1 1*((n:ℝ)/d^2) := add_le_add_right cap _
           _ = n*((1+earlyCoefficient 1 1)/d^2) := by ring
           _ < κ*n := (mul_lt_mul_of_pos_left rate np).trans_eq (mul_comm _ _)
    have bound := pr n k j idx mass pop env jp ν a target h ε hn thin zero ones ap ep early room
    have eq : passedPhysicalHorizon idx h \ passedPhysicalHorizon idx U={s | h<stopped idx s ∧ stopped idx s≤U} := by
      ext s
      simp only [passedPhysicalHorizon,Set.mem_diff,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount k))),not_lt]
    rw [eq]
    simpa only [terminalDisagreement,dif_pos (inferInstance : Nonempty (Fin (endCount k)))] using bound
  · have tp : 0<target := (Nat.ceil_pos.mpr (mul_pos κp np)).trans_le lower
    have az : a=0 := Fin.ext (Nat.eq_zero_of_not_pos ap)
    subst a
    have empty := zero_seed_terminal_disagreement j idx ν zero hn tp
    change (inputLaw j (fun _ => ν) 0 _).real _ / _≤_
    rw [empty,zero_div]
    positivity
end GTAll.Prescribed
