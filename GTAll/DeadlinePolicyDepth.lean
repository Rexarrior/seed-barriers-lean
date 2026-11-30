import GTAll.DeadlineObservedQueues

namespace GTAll.Service
open Finset GTAll.Clocks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
private theorem covered_tail (M : Model V C) (b : Edges V) (s : State V C) {n : ℕ}
    (e : Fin (n+1) ↪ V) (j : Fin (n+1)) (cover : ∀ v∈M.slow,v∉s.history.map Event.vertex → ∃ i,e i=v) :
    let t := appendBundle M s (selectedBundle M ∅ b s (e j) 0)
    ∀ v∈M.slow,v∉t.history.map Event.vertex → ∃ i,(j.succAboveEmb.trans e) i=v := by
  dsimp only
  intro v slow fresh
  obtain ⟨i,rfl⟩ := cover v slow (fun h => fresh (by simp [appendBundle,h]))
  have ne : i≠j := fun eq => fresh (by simp [appendBundle,selectedBundle,eq])
  obtain ⟨k,eq⟩ := Fin.exists_succAbove_eq ne
  exact ⟨k,congrArg e eq⟩

/-- Whenever the physical process reaches the entire requested horizon, its
actual policy leaf cannot have stopped prematurely. The policy tests both
original caps and every still unserved slow label at each guide state. -/
theorem physical_leaf_depth_of_reached (M : Model V C) (b : Edges V) (n k : ℕ)
    (e : Fin n ↪ V) (s guide : State V C)
    (cover : ∀ v∈M.slow,v∉guide.history.map Event.vertex → ∃ i,e i=v)
    (labs : s.history.map Event.vertex=guide.history.map Event.vertex)
    (seen : s.seen=guide.seen) (ranks : s.services=guide.services)
    (reached : (bundles M ∅ ∅ b k s).length=k) :
    let p := graphCalendarPolicy M b n k e guide
    ∀ l : p.Leaf,plannedLabels (p.branch l).2 e<+:
        (bundles M ∅ ∅ b k s).map (fun q => q.source.vertex) → (p.branch l).1=k := by
  induction n generalizing k s guide with
  | zero =>
    cases k with
    | zero => dsimp only; intro _ _; rfl
    | succ k =>
      cases a : next M ∅ ∅ b s with
      | none => simp [bundles,a] at reached
      | some q =>
        have live := (physical_minimum_gap M ∅ ∅ b s q 0 a).1
        rw [waiting_ignores_dates M M ∅ b s guide rfl rfl rfl labs] at live
        obtain ⟨i,_⟩ := cover _ (mem_filter.mp live).1 (mem_filter.mp live).2.2.1
        exact Fin.elim0 i
  | succ n ih =>
    cases k with
    | zero => dsimp only; intro _ _; rfl
    | succ k =>
      cases a : next M ∅ ∅ b s with
      | none => simp [bundles,a] at reached
      | some q =>
        have live := (physical_minimum_gap M ∅ ∅ b s q 0 a).1
        rw [waiting_ignores_dates M M ∅ b s guide rfl rfl rfl labs] at live
        obtain ⟨i,idx⟩ := cover _ (mem_filter.mp live).1 (mem_filter.mp live).2.2.1
        have len : s.history.length=guide.history.length := by simpa using congrArg List.length labs
        have prop := scheduled_properties M ∅ ∅ b s a
        have ok : (policyActive M b e guide).Nonempty ∧ guide.history.length≤M.massCap ∧ guide.services<M.serviceCap :=
          ⟨⟨i,mem_filter.mpr ⟨mem_univ _,idx ▸ live⟩⟩,len ▸ prop.2.2.2.1,ranks ▸ prop.2.2.2.2.1⟩
        dsimp only
        generalize plan : graphCalendarPolicy M b (n+1) (k+1) e guide=p
        rw [graphCalendarPolicy,dif_pos ok] at plan
        subst p
        rintro ⟨j,l⟩ pre
        change (e j.val::plannedLabels _ _) <+: _ at pre
        simp only [bundles,a,List.map_cons,List.cons_prefix_cons] at pre
        have eq : q=selectedBundle M ∅ b s (e j.val) q.source.time := by
          unfold next at a
          cases w : winner M ∅ b s with
          | none => simp [w] at a
          | some t =>
            simp [w] at a
            subst q
            have id := pre.1
            simp [selectedBundle,id]
        have sync := selected_ignores_dates M M.delay M.delay ∅ b s guide (e j.val) q.source.time 0 labs seen ranks
        simp only [withDelay] at sync
        rw [←eq] at sync
        have tail := ih k (j.val.succAboveEmb.trans e) (appendBundle M s q) _
          (covered_tail M b guide e j.val cover) sync.1 sync.2.1 sync.2.2 (by simpa [bundles,a] using reached) l pre.2
        exact congrArg Nat.succ tail

end GTAll.Service
