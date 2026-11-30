import GTAll.TimeOracle

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] [LinearOrder V] in
private theorem zero_initial_times (order : List (C × V)) (blocked : Finset C) :
    ∀ e∈(initial order blocked).history,e.time=0 := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  rfl

omit [Fintype V] in
theorem zero_birth_on_initial (M : Model V C) (order : List (C × V)) (blocked : Finset C)
    (b : Edges V) (u : V) {z : ℝ} (born : birth M.seed M.threshold b (initial order blocked).history u=some z) :
    z=0 := by
  by_cases seed : u∈M.seed
  · exact Option.some.inj (born.symm.trans (by simp [birth,seed]))
  · unfold birth at born
    simp only [if_neg seed] at born
    split at born
    · rename_i full
      obtain ⟨a,ha,eq⟩ := Option.map_eq_some'.mp born
      obtain ⟨pre,last⟩ := List.getLast?_eq_some_iff.mp ha
      have inside : a∈parents M.threshold b (initial order blocked).history u := by simp [last]
      have inInit := (List.mem_filter.mp (List.mem_of_mem_take inside)).1
      exact eq ▸ zero_initial_times order blocked _ inInit
    · contradiction

/-- Every prefix of services generated from an ordinary initialization is in
    physical time order, including equal-time vertices within each bundle. -/
theorem ordered_from_initial (M : Model V C) (order : List (C × V)) (blocked : Finset C)
    (T : Finset V) (b : Edges V) (f : ℕ) (delay : ∀ u∈M.slow,0≤M.delay u) :
    let s := initial order blocked
    (((bundles M T blocked b f s).foldl (appendBundle M) s).history).Pairwise (fun a b => a.time≤b.time) := by
  apply history_chronological M T blocked b f _ delay
  · apply List.pairwise_of_forall_mem_list
    intro e he q hq
    simp only [zero_initial_times order blocked e he,zero_initial_times order blocked q hq,le_refl]
  · intro e he w hw
    obtain ⟨slow,_,_,z,born,time⟩ := (calendar_slot_iff _ _ _ _ _ _ _ _).mp hw
    rw [zero_initial_times order blocked e he,time,zero_birth_on_initial M order blocked b _ born,zero_add]
    exact delay _ slow

/-- At the full deadline, any specified threshold-many distinct neighbors
    served early enough are sufficient to guarantee the nonseed service. -/
theorem slow_parents_due (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ v∈order,M.component v.2=some v.1)
    (delay : ∀ v∈M.slow,0≤M.delay v) (b : Edges V) (u : V) (slow : u∈M.slow)
    (ns : u∉M.seed) (positive : 0<M.threshold u) (P : Finset V) (size : M.threshold u≤P.card)
    (t : ℝ) (nonneg : 0≤t) (parents : ∀ v∈P,ServedBy M order b t v ∧ b s(u,v)=true) :
    ServedBy M order b (t+M.delay u) u := by
  let H := fullHistory M order b (t+M.delay u)
  have early : fullHistory M order b t <+: H := deadline_mono M order b (le_add_of_nonneg_right (delay u slow))
  have served (v) (hv : v∈P) : ∃ e∈H,e.vertex=v ∧ e.time≤t ∧ b s(u,v)=true := by
    obtain ⟨inside,edge⟩ := parents v hv
    obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    exact ⟨e,early.sublist.subset he,eq,full_by_time M order b t nonneg e he,edge⟩
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) (t+M.delay u)
  have sorted : H.Pairwise (fun a b => a.time≤b.time) :=
    ordered_from_initial A order ∅ ∅ b _ delay
  obtain ⟨z,ht,born⟩ := enough_before_birth M.seed M.threshold b H u t ns positive sorted P size served
  exact born_due_served M g order unique fixed b _ u slow born (add_le_add_right ht _)

end GTAll.Service
