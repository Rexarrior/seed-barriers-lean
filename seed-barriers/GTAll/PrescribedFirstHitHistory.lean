import GTAll.PrescribedConditionalFirstHit
import Mathlib.Probability.Process.Filtration
namespace GTAll.Clocks
open Set MeasureTheory ProbabilityTheory

noncomputable def rowHit (j : ℕ) (u : ℝ) := (firstOrdinaryHit j u) ⁻¹' ({true} : Set Bool)

private theorem hitMeas (j : ℕ) (u : ℝ) : MeasurableSet (rowHit j u) :=
  (first_ordinary_hit_measurable j u) (measurableSet_singleton _)

private theorem hitMono (j : ℕ) : Monotone (rowHit j) := by
  intro s t st w h
  simp only [rowHit,mem_preimage,mem_singleton_iff,firstOrdinaryHit,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,h.2.trans_le (ring_mono _ st)⟩

noncomputable def firstHitHistory (j : ℕ) := filtrationOfSet (hitMeas j)

/-- All surviving paths belong to a single atom of the entire observed
history through s, including the indicators at arbitrary real times. -/
theorem first_hit_history_atom (j : ℕ) (s : ℝ) (A : Set ((Fin j → ℝ) × ℕ))
    (hA : MeasurableSet[firstHitHistory j s] A) :
    (rowHit j s)ᶜ ⊆ A ∨ Disjoint (rowHit j s)ᶜ A := by
  classical
  let C := (rowHit j s)ᶜ
  let m : MeasurableSpace ((Fin j → ℝ) × ℕ) := {
    MeasurableSet' := fun a => ∀ x∈C,∀ y∈C,x∈a ↔ y∈a
    measurableSet_empty := fun _ _ _ _ => Iff.rfl
    measurableSet_compl := fun _ h x cx y cy => not_congr (h x cx y cy)
    measurableSet_iUnion := by
      intro f h x cx y cy
      simp only [mem_iUnion]
      exact exists_congr fun i => h i x cx y cy }
  have sub : firstHitHistory j s ≤ m := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i,lo,rfl⟩ x cx y cy
    exact iff_of_false (fun hx => cx (hitMono j lo hx)) (fun hy => cy (hitMono j lo hy))
  have same : ∀ x∈C,∀ y∈C,x∈A ↔ y∈A := sub A hA
  by_cases has : ∃ x∈C,x∈A
  · obtain ⟨x,cx,hx⟩ := has
    exact Or.inl (fun y cy => (same x cx y cy).mp hx)
  · exact Or.inr (Set.disjoint_left.mpr (fun {_} hx ha => has ⟨_,hx,ha⟩))

/-- Physical stopping probability tested against every event of the
first-indicator history, with the threshold initially unrevealed. -/
theorem first_hit_history_transition (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {s t : ℝ} (sn : 0≤s) (st : s≤t) (A : Set ((Fin j → ℝ) × ℕ))
    (hA : MeasurableSet[firstHitHistory j s] A) :
    let P := clockRowLaw j ν
    let F := firstHitCDF j (ν.real {1})
    P.real (A ∩ (rowHit j t \ rowHit j s)) =
      P.real (A ∩ (rowHit j s)ᶜ)*((F t-F s)/(1-F s)) := by
  intro P F
  rcases first_hit_history_atom j s A hA with all | none
  · have one : A ∩ (rowHit j t \ rowHit j s) = rowHit j t \ rowHit j s :=
      inter_eq_right.mpr (fun _ h => all h.2)
    have two : A ∩ (rowHit j s)ᶜ = (rowHit j s)ᶜ := inter_eq_right.mpr all
    have id := congrArg ENNReal.toReal (cond_mul_eq_inter (hitMeas j s).compl (rowHit j t) P)
    rw [ENNReal.toReal_mul] at id
    have eq : (rowHit j s)ᶜ ∩ rowHit j t = rowHit j t \ rowHit j s := by ext x; exact and_comm
    change (cond P (rowHit j s)ᶜ).real (rowHit j t)*P.real (rowHit j s)ᶜ =
      P.real ((rowHit j s)ᶜ ∩ rowHit j t) at id
    rw [eq] at id
    have transition := (original_first_hit_conditional_transition j ν sn).2.1 t st
    rw [one,two,←id,mul_comm]
    exact congrArg (fun a => P.real (rowHit j s)ᶜ*a) transition
  · have a : A ∩ (rowHit j s)ᶜ = ∅ := none.symm.inter_eq
    have b : A ∩ (rowHit j t \ rowHit j s) = ∅ := Set.eq_empty_iff_forall_not_mem.mpr
      (fun x h => Set.disjoint_left.mp none h.2.2 h.1)
    rw [a,b,measureReal_empty,zero_mul]
end GTAll.Clocks
