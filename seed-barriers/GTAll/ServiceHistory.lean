import GTAll.ServiceContacts

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

structure State (V C : Type*) where
  history : List (Event V)
  seen : Finset C
  services : ℕ

structure Model (V C : Type*) [DecidableEq V] where
  slow : Finset V
  seed : Finset V
  threshold : V → ℕ
  delay : V → ℝ
  component : V → Option C
  scan : List V
  walk : C → V → List V
  massCap : ℕ
  serviceCap : ℕ
  deadline : Option ℝ

structure Bundle (V C : Type*) where
  source : Event V
  hits : List (C × V)

/-- Whole-bundle transition, including the last bundle when its mass
    overshoots the cap or its nonordinary service exhausts the allowance. -/
def appendBundle (M : Model V C) (s : State V C) (q : Bundle V C) : State V C :=
  ⟨s.history ++ q.source :: expand M.walk q.source.time q.source.score q.hits,
   s.seen ∪ (q.hits.map Prod.fst).toFinset,s.services+1⟩

noncomputable def winner (M : Model V C) (T : Finset V) (b : Edges V) (s : State V C) :
    Option (Slot V) :=
  if s.history.length ≤ M.massCap ∧ s.services < M.serviceCap then
    (first (calendar M.slow M.seed T M.threshold M.delay b s.history)).filter
      fun w => M.deadline.all (fun t => decide ((ofLex w).1 ≤ t))
  else none

noncomputable def next (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) : Option (Bundle V C) :=
  (winner M T b s).map fun w =>
    let u := (ofLex w).2
    ⟨⟨u,(ofLex w).1,score M.seed M.threshold b s.history u⟩,
      contacts M.component u b blocked M.scan s.seen⟩

noncomputable def bundles (M : Model V C) (T : Finset V) (blocked : Finset C) (b : Edges V) :
    ℕ → State V C → List (Bundle V C)
  | 0,_ => []
  | k+1,s => match next M T blocked b s with
    | none => []
    | some q => q :: bundles M T blocked b k (appendBundle M s q)

omit [DecidableEq C] in
private theorem winner_delete (M : Model V C) (D T : Finset V) (b : Edges V) (s : State V C)
    (clean : ∀ e ∈ s.history,e.vertex ∉ D) {w : Slot V} (hw : winner M T b s = some w)
    (outside : (ofLex w).2 ∉ D) :
    winner M (T ∪ D) (GTAll.Energy.exterior (incident D) b) s = some w := by
  unfold winner at hw ⊢
  split at hw
  · rename_i permitted
    rw [if_pos permitted]
    cases h : first (calendar M.slow M.seed T M.threshold M.delay b s.history) with
    | none => simp [h] at hw
    | some a =>
      rw [h] at hw
      by_cases hd : M.deadline.all (fun t => decide ((ofLex a).1 ≤ t)) = true
      · simp [Option.filter,hd] at hw
        subst w
        rw [deleted_winner D M.slow M.seed T M.threshold M.delay b s.history clean h outside]
        simp [Option.filter,hd]
      · simp [Option.filter,hd] at hw
  · contradiction

/-- If every transmitter in the accumulated history survives and the next
    source survives, the exterior schedules it by the same deadline with its
    original score, including when a component it contacts is deleted. -/
theorem source_delete (M : Model V C) (D T : Finset V) (B blocked : Finset C)
    (b : Edges V) (s : State V C) (clean : ∀ e ∈ s.history,e.vertex ∉ D)
    {q : Bundle V C} (h : next M T blocked b s = some q) (survives : q.source.vertex ∉ D) :
    ∃ q', next M (T ∪ D) (blocked ∪ B) (GTAll.Energy.exterior (incident D) b) s = some q' ∧
      q'.source = q.source := by
  unfold next at h ⊢
  cases hw : winner M T b s with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    subst q
    rw [winner_delete M D T b s clean hw survives]
    simp [deleted_score D M.seed M.threshold b s.history clean survives]

/-- Before first transmission into a deleted component, or before the
    additional deleted nonordinary vertex serves, the full bundle agrees. -/
theorem next_delete (M : Model V C) (D T : Finset V) (B blocked : Finset C)
    (whole : ∀ v c, M.component v = some c → (v ∈ D ↔ c ∈ B))
    (b : Edges V) (s : State V C) (clean : ∀ e ∈ s.history,e.vertex ∉ D)
    {q : Bundle V C} (h : next M T blocked b s = some q)
    (survives : q.source.vertex ∉ D) (nocontact : ∀ t ∈ q.hits,t.1 ∉ B) :
    next M (T ∪ D) (blocked ∪ B) (GTAll.Energy.exterior (incident D) b) s = some q := by
  unfold next at h ⊢
  cases hw : winner M T b s with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    subst q
    rw [winner_delete M D T b s clean hw survives]
    simp [deleted_score D M.seed M.threshold b s.history clean survives,
      contacts_delete M.component D B blocked whole _ survives b _ _ nocontact]

/-- Every prefix ending before the first deleted transmission is present
    verbatim in the additionally deleted history from the common state. -/
theorem prefix_delete (M : Model V C) (D T : Finset V) (B blocked : Finset C)
    (whole : ∀ v c, M.component v = some c → (v ∈ D ↔ c ∈ B))
    (inside : ∀ c v w, w ∈ M.walk c v → M.component w = some c)
    (b : Edges V) (fuel : ℕ) (s : State V C) (clean : ∀ e ∈ s.history,e.vertex ∉ D)
    (pre : List (Bundle V C)) (hp : pre <+: bundles M T blocked b fuel s)
    (safe : ∀ q ∈ pre,q.source.vertex ∉ D ∧ ∀ t ∈ q.hits,t.1 ∉ B) :
    pre <+: bundles M (T ∪ D) (blocked ∪ B) (GTAll.Energy.exterior (incident D) b) fuel s := by
  induction fuel generalizing s pre with
  | zero =>
    simpa only [bundles] using hp
  | succ f ih =>
    cases pre with
    | nil => exact List.nil_prefix
    | cons a as =>
      cases hq : next M T blocked b s with
      | none => simp [bundles,hq] at hp
      | some q =>
        rw [bundles,hq] at hp
        obtain ⟨rfl,hp⟩ := List.cons_prefix_cons.mp hp
        obtain ⟨hsrc,hhits⟩ := safe _ List.mem_cons_self
        rw [bundles,next_delete M D T B blocked whole b s clean hq hsrc hhits]
        apply List.cons_prefix_cons.mpr
        refine ⟨rfl,ih _ ?_ _ hp (fun q h => safe q (List.mem_cons_of_mem _ h))⟩
        intro e he
        rcases List.mem_append.mp he with old | fresh
        · exact clean _ old
        rcases List.mem_cons.mp fresh with rfl | created
        · exact hsrc
        obtain ⟨t,ht,em⟩ := List.mem_flatMap.mp created
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp em
        exact fun hd => hhits t ht ((whole w t.1 (inside _ _ _ hw)).mp hd)

end GTAll.Service
