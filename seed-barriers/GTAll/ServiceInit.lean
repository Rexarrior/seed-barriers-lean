import GTAll.ServiceHistory

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Fixed chronological order of the seeded component traversals before
    deletions. The pairs are original component labels and original vertices. -/
def initial (order : List (C × V)) (blocked : Finset C) : State V C :=
  let remaining := order.filter (fun t => decide (t.1 ∉ blocked))
  ⟨remaining.map (fun t => ⟨t.2,0,0⟩),(remaining.map Prod.fst).toFinset,0⟩

omit [Fintype V] [LinearOrder V] in
theorem initial_delete (order : List (C × V)) (blocked B : Finset C)
    (unseeded : ∀ t ∈ order,t.1 ∉ B) :
    initial order (blocked ∪ B) = initial order blocked := by
  unfold initial
  have eq : order.filter (fun t => decide (t.1 ∉ blocked ∪ B)) =
      order.filter (fun t => decide (t.1 ∉ blocked)) := by
    apply List.filter_congr
    intro t ht
    simp [unseeded t ht]
  rw [eq]

omit [Fintype V] [LinearOrder V] in
theorem initial_clean (order : List (C × V)) (blocked B : Finset C) (D : Finset V)
    (components : V → Option C) (correct : ∀ t ∈ order,components t.2 = some t.1)
    (whole : ∀ v c,components v = some c → (v ∈ D ↔ c ∈ B))
    (unseeded : ∀ t ∈ order,t.1 ∉ B) :
    ∀ e ∈ (initial order blocked).history,e.vertex ∉ D := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  have h₀ := (List.mem_filter.mp ht).1
  exact fun z => unseeded _ h₀ ((whole t.2 t.1 (correct t h₀)).mp z)

theorem run_prefix_from_initial (M : Model V C) (order : List (C × V))
    (D T : Finset V) (B blocked : Finset C)
    (correct : ∀ t ∈ order,M.component t.2 = some t.1)
    (whole : ∀ v c,M.component v = some c → (v ∈ D ↔ c ∈ B))
    (unseeded : ∀ t ∈ order,t.1 ∉ B)
    (inside : ∀ c v w, w ∈ M.walk c v → M.component w = some c)
    (b : Edges V) (fuel : ℕ) (pre : List (Bundle V C))
    (hp : pre <+: bundles M T blocked b fuel (initial order blocked))
    (safe : ∀ q ∈ pre,q.source.vertex ∉ D ∧ ∀ t ∈ q.hits,t.1 ∉ B) :
    pre <+: bundles M (T ∪ D) (blocked ∪ B) (GTAll.Energy.exterior (incident D) b)
      fuel (initial order (blocked ∪ B)) := by
  rw [initial_delete order blocked B unseeded]
  exact prefix_delete M D T B blocked whole inside b fuel _
    (initial_clean order blocked B D M.component correct whole unseeded) pre hp safe

omit [Fintype V] [DecidableEq C] in
/-- Positive service delays ensure that every actual nonseed serves strictly
    after its last completing mark, even when many marks arrived in one bundle. -/
theorem birth_before_service (M : Model V C) {T : Finset V} {b : Edges V}
    {s : State V C} {u : V} {w : Slot V} (delays : 0<M.delay u)
    (hp : w ∈ (proposal M.slow M.seed T M.threshold M.delay b s.history u).toFinset) :
    ∃ t, birth M.seed M.threshold b s.history u = some t ∧ t < (ofLex w).1 := by
  unfold proposal at hp
  split at hp
  · cases h : birth M.seed M.threshold b s.history u with
    | none => simp [h] at hp
    | some t =>
      simp [h] at hp
      subst w
      exact ⟨t,rfl,by simpa using lt_add_of_pos_right t delays⟩
  · simp at hp

end GTAll.Service
