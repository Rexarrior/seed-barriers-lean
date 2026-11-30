import GTAll.ServiceComponentScore

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def completingEdges (u : V) (P : Finset V) (W : V → Finset (Sym2 V)) :=
  P.biUnion fun v => insert s(u,v) (W v)

omit [Fintype V] in
/-- The recursive edge set uses distinct edge coordinates. Its score still
    pays individually for every parent, also when different branches meet. -/
theorem completingEdges_card (u : V) (P : Finset V) (W : V → Finset (Sym2 V)) :
    (completingEdges u P W).card ≤ P.card + ∑ v ∈ P,(W v).card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ v ∈ P,((W v).card+1) := sum_le_sum (fun v _ => card_insert_le _ _)
    _ = _ := by simp [sum_add_distrib,Nat.add_comm]

/-- Combinatorial witness from the frozen threshold-one environment, exact
    seed set and the true variable contact/parent edges. -/
inductive Witness (M : Model V C) (order : List (C × V)) : V → Finset (Sym2 V) → Prop
  | initial (t : C × V) (ht : t ∈ order) : Witness M order t.2 ∅
  | seed (u : V) (hu : u ∈ M.seed) (slow : u ∈ M.slow) : Witness M order u ∅
  | parents (u : V) (slow : u ∈ M.slow) (ns : u ∉ M.seed) (P : Finset V)
      (fresh : u ∉ P) (size : P.card=M.threshold u) (W : V → Finset (Sym2 V))
      (sub : ∀ v ∈ P,Witness M order v (W v)) : Witness M order u (completingEdges u P W)
  | contact (u v w : V) (c : C) (slow : u ∈ M.slow) (root : M.component w=some c)
      (inside : M.component v=some c) (W : Finset (Sym2 V)) (src : Witness M order u W) :
      Witness M order v (insert s(u,w) W)

def Witnessed (M : Model V C) (order : List (C × V)) (b : Edges V) (e : Event V) :=
  ∃ W, Witness M order e.vertex W ∧ (∀ z ∈ W,b z=true) ∧ W.card≤e.score

theorem source_witness (M : Model V C) (order : List (C × V))
    (T : Finset V) (blocked : Finset C) (b : Edges V) (s : State V C)
    (uniq : (s.history.map Event.vertex).Nodup) (old : ∀ e ∈ s.history,Witnessed M order b e)
    {q : Bundle V C} (h : next M T blocked b s=some q) : Witnessed M order b q.source := by
  classical
  obtain ⟨slow,_,fresh,_,_,charge,_,size⟩ := scheduled_properties M T blocked b s h
  let u := q.source.vertex
  by_cases seed : u∈M.seed
  · exact ⟨∅,.seed u seed slow,by simp,by simp⟩
  · let Q := parents M.threshold b s.history u
    let P := labels Q
    have distinct := parents_distinct M.threshold b s.history u uniq
    have qc : P.card=M.threshold u := by
      change ((parents M.threshold b s.history u).map Event.vertex).toFinset.card=M.threshold u
      rw [List.toFinset_card_of_nodup distinct,List.length_map,size seed]
    have get (v : V) (hv : v∈P) : ∃ W,Witness M order v W ∧ (∀ z∈W,b z=true) ∧
        W.card≤scoreAt Q v ∧ b s(u,v)=true ∧ v∈s.history.map Event.vertex := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      have m := parent_prefix (H:=s.history) (P:=s.history) List.prefix_rfl he
      obtain ⟨W,tree,on,paid⟩ := old e m.1
      exact ⟨W,tree,on,paid.trans (scoreAt_mem he),m.2,List.mem_map.mpr ⟨e,m.1,rfl⟩⟩
    let W (v : V) := if hv : v∈P then (get v hv).choose else ∅
    have spec (v) (hv : v∈P) : Witness M order v (W v) ∧ (∀ z∈W v,b z=true) ∧
        (W v).card≤scoreAt Q v ∧ b s(u,v)=true ∧ v∈s.history.map Event.vertex := by
      simpa [W,hv] using (get v hv).choose_spec
    have no : u∉P := fun h => fresh (spec u h).2.2.2.2
    refine ⟨completingEdges u P W,.parents u slow seed P no qc W (fun v hv => (spec v hv).1),?_,?_⟩
    · intro z hz
      obtain ⟨v,hv,where_⟩ := mem_biUnion.mp hz
      rcases mem_insert.mp where_ with rfl | parent
      · exact (spec v hv).2.2.2.1
      · exact (spec v hv).2.1 z parent
    · calc
        _ ≤ P.card + ∑ v ∈ P,(W v).card := completingEdges_card _ _ _
        _ ≤ P.card + ∑ v ∈ P,scoreAt Q v := Nat.add_le_add_left
          (sum_le_sum (fun v hv => (spec v hv).2.2.1)) _
        _ = _ := by rw [charge,score,if_neg seed,qc,scoreAt_sum]

theorem bundle_witnesses (M : Model V C) (g : Geometry M) (order : List (C × V))
    (T : Finset V) (blocked : Finset C) (b : Edges V) (s : State V C)
    (uniq : (s.history.map Event.vertex).Nodup) (old : ∀ e ∈ s.history,Witnessed M order b e)
    {q : Bundle V C} (h : next M T blocked b s=some q) :
    ∀ e ∈ (appendBundle M s q).history,Witnessed M order b e := by
  have src := source_witness M order T blocked b s uniq old h
  have prop := scheduled_properties M T blocked b s h
  intro e he
  rcases List.mem_append.mp he with prev | now
  · exact old _ prev
  rcases List.mem_cons.mp now with rfl | inside
  · exact src
  obtain ⟨⟨c,w⟩,hit,hw⟩ := List.mem_flatMap.mp inside
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have contact := entering_contact _ _ _ _ _ _ (prop.2.2.2.2.2.2.1 ▸ hit)
  obtain ⟨W,tree,on,paid⟩ := src
  refine ⟨insert s(q.source.vertex,w) W,.contact _ v w c prop.1 contact.1
    ((g.walk_mem _ _ _).mp hv) _ tree,?_,(card_insert_le _ _).trans (Nat.add_le_add_right paid _)⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | parent
  · exact contact.2.1
  · exact on _ parent

theorem physical_witnesses (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ t∈order,M.component t.2=some t.1)
    (T : Finset V) (blocked : Finset C) (b : Edges V) (f : ℕ) :
    let s := initial order blocked
    ∀ e ∈ ((bundles M T blocked b f s).foldl (appendBundle M) s).history,Witnessed M order b e := by
  have loop (f : ℕ) (s : State V C) (good : Valid M s) (old : ∀ e∈s.history,Witnessed M order b e) :
      ∀ e ∈ ((bundles M T blocked b f s).foldl (appendBundle M) s).history,Witnessed M order b e := by
    induction f generalizing s with
    | zero => exact old
    | succ f ih =>
      rw [bundles]
      split
      · exact old
      · rename_i q choice
        exact ih _ (valid_step M g T blocked b s good choice)
          (bundle_witnesses M g order T blocked b s good.unique old choice)
  apply loop f _ (initial_valid M order blocked unique fixed)
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  exact ⟨∅,.initial t (List.mem_filter.mp ht).1,by simp,by simp⟩

omit [Fintype V] in
/-- Any original edge missing from a witness may be erased while all its
    required bits stay present in the forced-off graph. -/
theorem erase_nonwitness (b : Edges V) (W : Finset (Sym2 V)) (on : ∀ z∈W,b z=true)
    (e : Sym2 V) (outside : e∉W) : ∀ z∈W,Function.update b e false z=true := by
  intro z hz
  have ne : z≠e := fun eq => outside (eq ▸ hz)
  rw [Function.update_of_ne ne]
  exact on z hz

end GTAll.Service
