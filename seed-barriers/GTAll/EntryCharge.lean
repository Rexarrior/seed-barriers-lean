import GTAll.PhysicalRoot
import GTAll.NormalizedEntry

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def contactList (qs : List (Bundle V C)) : List (C × Sym2 V) :=
  qs.flatMap fun q => q.hits.map fun a => (a.1,s(q.source.vertex,a.2))

private theorem fresh_component_labels (M : Model V C) (T : Finset V) (B : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) :
    ∀ a ∈ contactList (bundles M T B b f s),a.1∉s.seen := by
  induction f generalizing s with
  | zero => simp [bundles,contactList]
  | succ f ih =>
    cases take : next M T B b s with
    | none => simp [bundles,take,contactList]
    | some q =>
      intro a ha
      simp only [bundles,take,contactList,List.flatMap_cons,List.mem_append] at ha
      rcases ha with hit | tail
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
        obtain ⟨c,w⟩ := z
        exact (entering_contact _ _ _ _ _ _ ((scheduled_properties M T B b s take).2.2.2.2.2.2.1 ▸ hz)).2.2.2
      · exact fun h => ih (appendBundle M s q) a tail (mem_union_left _ h)

theorem unique_entry_addresses (M : Model V C) (T : Finset V) (B : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) :
    ((contactList (bundles M T B b f s)).map Prod.fst).Nodup := by
  induction f generalizing s with
  | zero => simp [bundles,contactList]
  | succ f ih =>
    cases take : next M T B b s with
    | none => simp [bundles,take,contactList]
    | some q =>
      let tail := bundles M T B b f (appendBundle M s q)
      have eq : ((contactList (bundles M T B b (f+1) s)).map Prod.fst)=q.hits.map Prod.fst ++
          (contactList tail).map Prod.fst := by simp [bundles,take,contactList,tail,List.map_map,Function.comp_def]
      rw [eq]
      have hits := (scheduled_properties M T B b s take).2.2.2.2.2.2.1
      apply (hits ▸ unique_contacts M.component q.source.vertex b B M.scan s.seen).append (ih _)
      intro c first second
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp second
      exact fresh_component_labels M T B b f (appendBundle M s q) a ha
        (mem_union_right _ (List.mem_toFinset.mpr (eq ▸ first)))

private theorem same_label_same_pair {D E : Type*} (l : List (D × E))
    (h : (l.map Prod.fst).Nodup) {a b : D × E} (ha : a∈l) (hb : b∈l) (same : a.1=b.1) : a=b := by
  induction l with
  | nil => simp at ha
  | cons t ts ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | inTailA
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact False.elim (fresh (List.mem_map.mpr ⟨b,hb,same.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (fresh (List.mem_map.mpr ⟨a,inTailA,same⟩))
      · exact ih nd inTailA hb

/-- At most one present original edge can claim the same switched-on direct
    root in a fixed upper graph. This uses the first actual entry address. -/
theorem direct_address_unique (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (t : ℝ) (deadline : M.deadline=some t) (c : C) :
    ({e : Sym2 V | b e=true ∧ ¬crossesCaps M order (Function.update b e false) t ∧ DirectRoot M order b e t c} : Set (Sym2 V)).Subsingleton := by
  let s := initial order (∅ : Finset C)
  let Q := bundles M ∅ ∅ b M.serviceCap s
  have charged (e) (on : b e=true) (switch : ¬crossesCaps M order (Function.update b e false) t)
      (root : DirectRoot M order b e t c) : (c,e)∈contactList Q := by
    obtain ⟨q,hq,w,hit,eq⟩ := direct_root_actual M g order unique fixed complete scan b e t deadline switch root
    have config : Function.update b e true=b := by simpa only [←on] using Function.update_eq_self e b
    rw [config] at hq
    apply List.mem_flatMap.mpr
    exact ⟨q,hq,List.mem_map.mpr ⟨(c,w),hit,by simp [eq]⟩⟩
  intro e he e' he'
  have h := unique_entry_addresses M ∅ ∅ b M.serviceCap s
  exact congrArg Prod.snd (same_label_same_pair (contactList Q) h (charged e he.1 he.2.1 he.2.2)
    (charged e' he'.1 he'.2.1 he'.2.2) rfl)

end GTAll.Service
