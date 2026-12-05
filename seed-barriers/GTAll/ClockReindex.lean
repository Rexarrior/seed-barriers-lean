import GTAll.ClockBootstrap
import GTAll.FlattenClocks

namespace GTAll.Clocks

open Finset MeasureTheory GTAll.ClockQueue

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def indexEnds (d : V → ℕ) : Fin (∑ i,d i) ≃ (Σ i,Fin (d i)) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def originalTime {n : ℕ} {d : V → ℕ} (e : Fin n ≃ (Σ i,Fin (d i))) (x : ∀ i,Fin (d i) → ℝ)
    (a : Fin n) := x (e a).1 (e a).2

omit [DecidableEq V] in
theorem original_law {n : ℕ} (d : V → ℕ) (e : Fin n ≃ (Σ i,Fin (d i))) :
    MeasurePreserving (originalTime e) (Measure.pi (fun i => Measure.pi (fun _ : Fin (d i) => lifetime)))
      (Measure.pi (fun _ : Fin n => lifetime)) := by
  have reindex : MeasurePreserving (fun w : (Σ i,Fin (d i)) → ℝ => w ∘ e)
      (Measure.pi (fun _ : (Σ i,Fin (d i)) => lifetime)) (Measure.pi (fun _ : Fin n => lifetime)) := by
    convert measurePreserving_piCongrLeft (fun _ : Fin n => lifetime) e.symm using 1
    funext w i; simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  exact reindex.comp (flatten_law d)

omit [Fintype V] in
theorem incident_row {n : ℕ} {d : V → ℕ} (e : Fin n ≃ (Σ i,Fin (d i)))
    (pred : Fin n → Prop) [DecidablePred pred] (i : V) :
    (row (fun a => (e a).1) (univ.filter pred) i).card=
      (univ.filter (fun j : Fin (d i) => pred (e.symm ⟨i,j⟩))).card := by
  let put := fun j : Fin (d i) => e.symm ⟨i,j⟩
  have inj : Function.Injective put := by
    intro a b eq
    exact eq_of_heq (Sigma.mk.inj (e.symm.injective eq)).2
  have eq : (row (fun a => (e a).1) (univ.filter pred) i)=
      (univ.filter (fun j : Fin (d i) => pred (put j))).image put := by
    ext a
    simp only [row,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨ok,which⟩
      obtain ⟨j,pair⟩ : ∃ j : Fin (d i),e a=⟨i,j⟩ := by
        generalize h : e a=z at which ⊢
        obtain ⟨v,j⟩ := z
        change v=i at which
        subst v; exact ⟨j,rfl⟩
      have h : put j=a := e.symm_apply_eq.mpr pair.symm
      exact ⟨j,h ▸ ok,h⟩
    · rintro ⟨j,ok,rfl⟩
      exact ⟨ok,by simp [put]⟩
  rw [eq,card_image_of_injective _ inj]

omit [Fintype V] in
theorem clock_row_identities {n : ℕ} {d : V → ℕ} (e : Fin n ≃ (Σ i,Fin (d i)))
    (x : ∀ i,Fin (d i) → ℝ) (u : ℝ) (i : V) :
    (row (fun a => (e a).1) univ i).card=d i ∧
    (row (fun a => (e a).1) (expiredSet (originalTime e x) u) i).card=ringCount u (x i) := by
  constructor
  · simpa using incident_row e (fun _ => True) i
  · unfold expiredSet; rw [incident_row]
    have atEnd (j : Fin (d i)) : originalTime e x (e.symm ⟨i,j⟩)=x i j :=
      congrArg (fun y : Σ i,Fin (d i) => x y.1 y.2) (e.apply_symm_apply ⟨i,j⟩)
    simp [atEnd,ringCount,expired]

/-- This identifies the integer-valued pathwise inactive mass with the very
    observable integrated in the exact physical-time drift formula. -/
theorem original_inactive {n : ℕ} {d : V → ℕ} (e : Fin n ≃ (Σ i,Fin (d i)))
    (w : ∀ i,(Fin (d i) → ℝ) × ℕ) (seed : Finset V) (u : ℝ) :
    (inactive (fun a => (e a).1) (fun i => (w i).2) seed
      (expiredSet (originalTime e (fun i => (w i).1)) u):ℝ)=
      ∑ i,if i∉seed then inactiveEnds (d i) u (w i) else 0 := by
  unfold inactive
  push_cast
  apply sum_congr rfl
  intro i _
  obtain ⟨degree,count⟩ := clock_row_identities e (fun i => (w i).1) u i
  rw [degree,count]
  have le : ringCount u (w i).1≤d i := (card_filter_le _ _).trans_eq (by simp)
  by_cases seedI : i∈seed <;> by_cases hit : ringCount u (w i).1<(w i).2 <;>
    simp [seedI,hit,inactiveEnds,Nat.cast_sub le]

end GTAll.Clocks
