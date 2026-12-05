import Mathlib.Combinatorics.SimpleGraph.LapMatrix

namespace GTAll
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (R : V → ℕ)

/-- One synchronous round, including all vertices that were already active. -/
def step (A : Finset V) : Finset V :=
  A ∪ univ.filter (fun v => R v ≤ (G.neighborFinset v ∩ A).card)

theorem subset_step (A : Finset V) : A ⊆ step G R A := subset_union_left

theorem step_mono : Monotone (step G R) := by
  intro A B h v hv
  rcases mem_union.mp hv with hA | hhit
  · exact mem_union_left _ (h hA)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hhit).2.trans
      (card_le_card (inter_subset_inter (Subset.rfl) h))⟩)

theorem stable_by (A : Finset V) :
    ∃ t ≤ Fintype.card V - A.card,
      step G R ((step G R)^[t] A) = (step G R)^[t] A := by
  by_cases h : step G R A = A
  · exact ⟨0, Nat.zero_le _, h⟩
  have hg := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_step G R A, Ne.symm h⟩)
  have hmax := card_le_univ (step G R A)
  obtain ⟨t, ht, hf⟩ := stable_by (step G R A)
  exact ⟨t+1, by omega, by simpa only [Function.iterate_succ_apply] using hf⟩
termination_by Fintype.card V - A.card
decreasing_by omega

theorem iter_subset_fixed {S C : Finset V} (hs : S ⊆ C) (hc : step G R C = C) (t : ℕ) :
    (step G R)^[t] S ⊆ C := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (step_mono G R ih).trans hc.le

def closure (S : Finset V) : Finset V := (step G R)^[Fintype.card V] S

theorem closure_fixed (S : Finset V) : step G R (closure G R S) = closure G R S := by
  obtain ⟨t, ht, hf⟩ := stable_by G R S
  have hn : t ≤ Fintype.card V := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  change step G R ((step G R)^[Fintype.card V] S) = _
  simp only [closure, hk, Nat.add_comm t k, Function.iterate_add_apply,
    Function.iterate_fixed hf k, hf]

theorem seed_subset_iter (S : Finset V) (t : ℕ) : S ⊆ (step G R)^[t] S := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact subset_step G R _)

theorem closure_least (S : Finset V) :
    S ⊆ closure G R S ∧ step G R (closure G R S) = closure G R S ∧
    ∀ C, S ⊆ C → step G R C = C → closure G R S ⊆ C :=
  ⟨seed_subset_iter G R S _, closure_fixed G R S, fun _ hs hc => iter_subset_fixed G R hs hc _⟩

theorem closure_mono : Monotone (closure G R) := (step_mono G R).iterate _

/-- An increasing legal schedule is fair if every vertex eligible at some
    time appears at some later time. It has the same union as all synchronous rounds. -/
theorem fair_schedule (S : Finset V) (A : ℕ → Finset V) (start : A 0 = S)
    (inc : Monotone A) (legal : ∀ t, A (t+1) ⊆ step G R (A t))
    (fair : ∀ t v, v ∈ step G R (A t) → ∃ u ≥ t, v ∈ A u) (v : V) :
    (∃ t, v ∈ A t) ↔ v ∈ closure G R S := by
  classical
  have hs (t : ℕ) : A t ⊆ closure G R S := by
    induction t with
    | zero => rw [start]; exact (closure_least G R S).1
    | succ t ih =>
      exact (legal t).trans ((step_mono G R ih).trans (closure_fixed G R S).le)
  let U := univ.filter (fun w => ∃ t, w ∈ A t)
  have hu (w : V) : w ∈ U ↔ ∃ t, w ∈ A t := by simp [U]
  have ex (w : V) (hw : w ∈ U) := (hu w).mp hw
  let time (w : V) := if h : w ∈ U then (ex w h).choose else 0
  let last := U.sup time
  have eqU : A last = U := by
    ext w
    refine ⟨fun h => (hu w).mpr ⟨last,h⟩, fun hw => ?_⟩
    have htime : w ∈ A (time w) := by simpa [time, hw] using (ex w hw).choose_spec
    exact inc (le_sup (f := time) hw) htime
  have fixed : step G R U = U := by
    apply Subset.antisymm _ (subset_step G R U)
    intro w hw
    obtain ⟨j, _, hj⟩ := fair last w (eqU.symm ▸ hw)
    exact (hu w).mpr ⟨j,hj⟩
  exact ⟨fun ⟨t,h⟩ => hs t h, fun h => (hu v).mp ((closure_least G R S).2.2 U
    (fun w hw => (hu w).mpr ⟨0,start.symm ▸ hw⟩) fixed h)⟩

/-- Any vertex whose threshold exceeds its degree enters only as a seed. -/
theorem blocked_vertex (S : Finset V) (v : V) (h : G.degree v < R v) :
    v ∈ closure G R S ↔ v ∈ S := by
  refine ⟨?_, fun hv => (closure_least G R S).1 hv⟩
  have aux (t : ℕ) : v ∈ (step G R)^[t] S → v ∈ S := by
    induction t with
    | zero => exact id
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      intro hv
      rcases mem_union.mp hv with old | new
      · exact ih old
      · have hit := (mem_filter.mp new).2
        have bound := card_le_card (inter_subset_left :
          G.neighborFinset v ∩ (step G R)^[t] S ⊆ G.neighborFinset v)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at bound
        omega
  exact aux _

end GTAll
