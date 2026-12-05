import GTAll.PhysicalSigns
import GTAll.RareIndicatorCount

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.Endpoints
set_option autoImplicit false
variable {n k : ℕ} {deg : Fin n → ℕ}

noncomputable def actualRows (u : ℝ) (z : ClockInput deg) (i : Fin n) : ℕ × ℕ :=
  (ringCount u (z.2 i),z.1.2 i)

private theorem count_filter (z : Fin n → ℕ × ℕ) (f : ℕ × ℕ → Bool) :
    (Finset.univ.filter (fun i => f (z i)=true)).card=countTrue (fun _ : Fin n => f) z := by
  rw [countTrue,Finset.card_filter]
  push_cast
  apply sum_congr rfl; intro i _
  by_cases h : f (z i)=true <;> simp [h]

/-- The literal cardinals controlled by the two endpoint inequalities of the
    paper, including the upper terminal inactive count and threshold-two count. -/
theorem cardinal_tests (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    (z : ClockInput deg) (u : ℝ) (T : Finset (Fin n)) :
    let A := active (fun e => (idx e).1) z.1.2 z.1.1 (expiredSet (originalTime idx z.2) u)
    let rows := actualRows u z
    (T⊆A → (T.card:ℝ)≤z.1.1.card+countTrue (fun _ => fun w : ℕ × ℕ => decide (w.2≤w.1)) rows) ∧
    (A⊆T → (n:ℝ)-T.card≤countTrue (fun _ => pairMiss) rows ∧ countTrue (fun _ => pairTwo) rows≤T.card) := by
  let row := actualRows u z
  let f := fun w : ℕ × ℕ => decide (w.2≤w.1)
  let hits := univ.filter (fun i => f (row i)=true)
  have mate : active (fun e => (idx e).1) z.1.2 z.1.1 (expiredSet (originalTime idx z.2) u)=z.1.1 ∪ hits := by
    unfold active; congr 1
    ext i; simp [hits,row,f,actualRows,(clock_row_identities idx z.2 u i).2]
  have hi : (hits.card:ℝ)=countTrue (fun _ => f) row := count_filter row f
  dsimp only; rw [mate]
  constructor
  · intro sub
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [←hi]; exact_mod_cast h
  · intro sub
    have allHits : hits⊆T := (subset_union_right (s₁:=z.1.1)).trans sub
    have miss : univ.filter (fun i => pairMiss (row i)=true)=hitsᶜ := by
      ext i; simp [hits,pairMiss,f]
    have two : univ.filter (fun i => pairTwo (row i)=true)⊆hits := by
      intro i hi
      have t := (mem_filter.mp hi).2
      have h : 2≤(row i).1 ∧ (row i).2=2 := of_decide_eq_true t
      exact mem_filter.mpr ⟨mem_univ _,decide_eq_true (by rw [h.2]; exact h.1)⟩
    rw [←count_filter row pairMiss,←count_filter row pairTwo,miss,card_compl,Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ hits)]
    exact ⟨sub_le_sub_left (by exact_mod_cast card_le_card allHits) _,by exact_mod_cast card_le_card (two.trans allHits)⟩

/-- The lower endpoint count lies inside the threshold-two part of the
    attained closure, including its threshold labels. -/
theorem terminal_two_subset (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    (z : ClockInput deg) (u : ℝ) (T : Finset (Fin n))
    (reach : active (fun e => (idx e).1) z.1.2 z.1.1 (expiredSet (originalTime idx z.2) u)⊆T) :
    countTrue (fun _ => pairTwo) (actualRows u z)≤((T.filter (fun i => z.1.2 i=2)).card:ℝ) := by
  rw [←count_filter (actualRows u z) pairTwo]
  apply Nat.cast_le.mpr; apply card_le_card
  intro i hit
  have h : 2≤ringCount u (z.2 i) ∧ z.1.2 i=2 := of_decide_eq_true (mem_filter.mp hit).2
  refine mem_filter.mpr ⟨reach ?_,h.2⟩
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [h.2,(clock_row_identities idx z.2 u i).2]
  exact h.1

variable [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]

theorem lift_clocks (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun z : ClockInput deg => fun i => (z.2 i,z.1.2 i))
      (inputLaw deg ν a ha) (Measure.pi (fun i => clockRowLaw (deg i) (ν i))) := by
  let R := Measure.pi ν
  let C := Measure.pi (fun i => Measure.pi (fun _ : Fin (deg i) => lifetime))
  let S := seeds a ha
  have swap : MeasurePreserving Prod.swap (R.prod C) (C.prod R) := Measure.measurePreserving_swap
  have projection : MeasurePreserving Prod.snd (S.prod (R.prod C)) (R.prod C) := ⟨measurable_snd,by simp [S]⟩
  exact ((clock_threshold_rows deg ν).comp swap).comp
    (projection.comp (measurePreserving_prodAssoc S R C))

theorem sample_endpoint [Nonempty (Fin n)] (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (u : ℝ) {e : ℝ} (ep : 0<e) :
    let M := ∑ i,((marksLaw (deg i) u).prod (ν i)).real {x | x.1<x.2}
    let T := ∑ i,(ν i).real {2}*(marksLaw (deg i) u).real (Set.Ici 2)
    (inputLaw deg ν a ha).real {w | M+e<countTrue (fun _ => pairMiss) (actualRows u w) ∨
      countTrue (fun _ => pairTwo) (actualRows u w)<T-e}≤2*Real.exp (-2*e^2/n) := by
  let M := ∑ i,((marksLaw (deg i) u).prod (ν i)).real {x | x.1<x.2}
  let T := ∑ i,(ν i).real {2}*(marksLaw (deg i) u).real (Set.Ici 2)
  let E := {w : Fin n → ℕ × ℕ | M+e<countTrue (fun _ => pairMiss) w ∨ countTrue (fun _ => pairTwo) w<T-e}
  have rows := clock_test_law deg u ν
  have law := rows.comp (lift_clocks (deg:=deg) a ha ν)
  have h := congrArg ENNReal.toReal (law.measure_preimage E.to_countable.measurableSet.nullMeasurableSet)
  have v := congrArg ENNReal.toReal (rows.measure_preimage E.to_countable.measurableSet.nullMeasurableSet)
  exact h.le.trans (v.ge.trans (by simpa only [Fintype.card_fin] using clock_endpoint_deviation deg ν u ep))

end GTAll.ClockMargins
