import GTAll.PrescribedObservedSurvival
import GTAll.PrescribedWindowEarlySurvivalLimit
import GTAll.PrescribedGraphTransfer

namespace GTAll.Prescribed
open MeasureTheory Finset GTAll.Clocks GTAll.ClockMargins GTAll.ClockQueue GTAll.GraphPorts GTAll.Enumeration GTAll.Pairing
open Classical
set_option maxHeartbeats 850000

/-- Simplicity of the actual completed matching on the independent vertex clock rows. -/
noncomputable def completedSimpleEvent {n k : ℕ} {j : Fin n → ℕ}
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) : Set (ClockInput j) :=
  {z | if _ : Nonempty (Fin (endCount k)) then
    SimpleEnds (fun e => (idx e).1) (pairMate (allPairs (fun e => (idx e).1) z.1.2 z.1.1 k (originalTime idx z.2))) else True}

/-- Direct early-history comparison specialized to survival past h. It uses the
same completed matching and the same clocks for the survival and simplicity
events, and applies simultaneously to all exact seed budgets. -/
theorem physical_conditioned_survival_gap {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i)))
    (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (graph : Nonempty (DegreeGraphs (fun e => (idx e).1)))
    (m : ℕ) {d h : ℝ} (d1 : 1≤d) (np : 0<n) (mass : (endCount k:ℝ)=n*d)
    (degree : ∀ i,(j i:ℝ)≤2*d) (small : 4*m≤endCount k) (mp : 0<m)
    (capTime : 4*(endCount k:ℝ)*h≤(m:ℝ)) (hn : 0≤h)
    (a : ℕ) (ha : a≤Fintype.card (Fin n)) :
    let P := inputLaw j ν a ha
    let A := passedPhysicalHorizon idx h
    let S := completedSimpleEvent idx
    |P.real (A ∩ S)/P.real S-P.real A|≤24*(m:ℝ)*d/n+Real.exp (-(2*(Real.exp (-(1/2:ℝ))-1/2)^2)*m) := by
  intro P A S
  let E := Fin (endCount k)
  let L := Finset (Fin n) × (Fin n → ℕ)
  let own := fun e : E => (idx e).1
  let μ := (seeds (V:=Fin n) a ha).prod (Measure.pi ν)
  let Q := μ.prod (clockProduct (endCount k))
  let D := ⌊2*d⌋₊
  have upper : (D:ℝ)≤2*d := Nat.floor_le (by linarith)
  have deg (i : Fin n) : (ownerRow own i).card≤D := by
    have row : (ownerRow own i).card=j i := (clock_row_identities idx (fun _ _ => 0) 0 i).1
    rw [row]
    exact Nat.le_floor (degree i)
  obtain ⟨I,_,comp⟩ := physical_history_family own (Prod.snd : L → Fin n → ℕ)
    (Prod.fst : L → Finset (Fin n)) μ D m n d1 np mass deg upper graph small mp capTime
  let event (l : L) (_ : Fin k → ℝ) := activeAfterObserved own l.2 l.1 univ ∅
  have sections (l : L) (p : List (E × E)) : MeasurableSet {z | event l z p} := by
    by_cases test : activeAfterObserved own l.2 l.1 univ ∅ p <;> simp [event,test]
  have bound := comp event sections
  let sch (l : L) (q : Equiv.Perm E) := schedule (reserveEnd own l.2 l.1) (addMark own l.2 l.1) k ∅ (priorityList q)
  let full (v : L × (E → ℝ)) := allPairs own v.1.2 v.1.1 k v.2
  let live := {v : L × (E → ℝ) | h<haltTime own v.1.2 v.1.1 k v.2}
  let sim := {v : L × (E → ℝ) | SimpleEnds own (pairMate (full v))}
  let obs := {v : L × (E → ℝ) | activeAfterObserved own v.1.2 v.1.1 univ ∅
    ((full v).takeWhile (fun e => decide (v.2 e.2≤h)))}
  have confirmed : ∀ᵐ w ∂clockProduct (endCount k),∀ l : L,
      ((l,w)∈obs ↔ (l,w)∈live) := ae_all_iff.mpr (fun l => physical_survival_observable own l.2 l.1 h hn)
  have same : obs =ᵐ[Q] live := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=clockProduct (endCount k))).ae confirmed] with v ok
    exact propext (ok v.1)
  have ml : MeasurableSet live := clock_assignment_sections (fun l : L => {w | h<haltTime own l.2 l.1 k w})
    (fun l => measurableSet_lt measurable_const (halt_measurable own l.2 l.1 k))
  have ms : MeasurableSet sim := by
    apply clock_assignment_sections (fun l : L => {w | SimpleEnds own (pairMate (allPairs own l.2 l.1 k w))})
    intro l
    apply rank_sections (fun q : Equiv.Perm E => {_w : E → ℝ | SimpleEnds own (pairMate (sch l q))})
    intro q
    by_cases hit : SimpleEnds own (pairMate (sch l q))
    · convert (MeasurableSet.univ : MeasurableSet (Set.univ : Set (E → ℝ))) using 1
      ext w; simp only [Set.mem_setOf_eq,Set.mem_univ,Set.mem_empty_iff_false,hit]; tauto
    · convert (MeasurableSet.empty : MeasurableSet (∅ : Set (E → ℝ))) using 1
      ext w; simp only [Set.mem_setOf_eq,Set.mem_univ,Set.mem_empty_iff_false,hit]; tauto
  let T := Prod.map (id : L → L) (originalTime idx)
  have law := (MeasurePreserving.id μ).prod (original_law j idx)
  have aeq : A=T ⁻¹' live := by
    ext z
    simp only [A,passedPhysicalHorizon,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount k))),Set.mem_preimage]
    rfl
  have seq : S=T ⁻¹' sim := by
    ext z
    simp only [S,completedSimpleEvent,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount k))),Set.mem_preimage]
    rfl
  change |Q.real (obs ∩ sim)/Q.real sim-Q.real obs|≤_ at bound
  rw [measureReal_congr (same.inter Filter.EventuallyEq.rfl),measureReal_congr same] at bound
  rw [aeq,seq,←Set.preimage_inter]
  have pre (B : Set (L × (E → ℝ))) (hm : MeasurableSet B) : P.real (T ⁻¹' B)=Q.real B :=
    law.measureReal_preimage hm.nullMeasurableSet
  rw [pre _ (ml.inter ms),pre _ ms,pre _ ml]
  exact bound
end GTAll.Prescribed
