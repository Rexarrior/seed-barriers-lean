import GTAll.ServiceCoordinates
import GTAll.ServiceStatistics

namespace GTAll.Service
open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Freeze every unfixed original edge with a transmitting endpoint in the
    completed record. Revealing this larger finite record still leaves every
    edge between two unused vertices unread. -/
def readEdges (M : Model V C) (H : List (Event V)) : Finset (Sym2 V) :=
  (randomEdges M.slow).filter (fun e => ∃ v ∈ labels H,v∈e)

omit [DecidableEq C] in
private theorem observed (M : Model V C) (H : List (Event V)) {u w : V}
    (su : u∈M.slow) (neq : u≠w) (visible : u∈labels H ∨ w∈labels H) :
    s(u,w) ∈ readEdges M H := by
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,fun h => neq (Sym2.mk_isDiag_iff.mp h),u,su,Sym2.mem_mk_left _ _⟩,?_⟩
  rcases visible with hu | hw
  · exact ⟨u,hu,Sym2.mem_mk_left _ _⟩
  · exact ⟨w,hw,Sym2.mem_mk_right _ _⟩

omit [DecidableEq C] in
private theorem same_history_parents (M : Model V C) (x y : Edges V) (past final : List (Event V))
    (hp : past <+: final) (agree : ∀ i∈readEdges M final,x i=y i) (u : V)
    (slow : u∈M.slow) (fresh : u∉past.map Event.vertex) :
    parents M.threshold x past u=parents M.threshold y past u := by
  unfold parents
  congr 1
  apply List.filter_congr
  intro e he
  have neq : u ≠ e.vertex := fun eq => fresh (List.mem_map.mpr ⟨e,he,eq.symm⟩)
  exact agree _ (observed M final slow neq (Or.inr (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨e,hp.sublist.subset he,rfl⟩))))

private theorem same_source_row (M : Model V C) (g : Geometry M) (x y : Edges V)
    (H : List (Event V)) (agree : ∀ i ∈ readEdges M H,x i=y i) (u : V) (slow : u∈M.slow)
    (served : u∈labels H) (T : Finset C) (vs : List V) (seen : Finset C) :
    contacts M.component u x T vs seen=contacts M.component u y T vs seen := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    cases hv : M.component v with
    | none => simpa [contacts,hv] using ih seen
    | some c =>
      have neq : u≠v := by rintro rfl; rw [g.slow _ slow] at hv; contradiction
      simp only [contacts,hv,agree _ (observed M H slow neq (Or.inl served))]
      split <;> simp [ih]

/-- Every completion of unread original edges gives exactly the same physical
    history, including the fact that no next service occurs before the deadline
    if that is the reason the run stopped. -/
theorem completed_history_cylinder (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (x y : Edges V) (f : ℕ) (s : State V C)
    (agree : ∀ i ∈ readEdges M ((bundles M T blocked x f s).foldl (appendBundle M) s).history,x i=y i) :
    bundles M T blocked x f s = bundles M T blocked y f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    let bs := bundles M T blocked x (f+1) s
    let H := (bs.foldl (appendBundle M) s).history
    have old : s.history <+: H := history_grows M s bs
    have cal : calendar M.slow M.seed T M.threshold M.delay x s.history =
        calendar M.slow M.seed T M.threshold M.delay y s.history := by
      unfold calendar
      apply biUnion_congr rfl; intro u _
      by_cases avail : u∈M.slow ∧ u∉T ∧ u∉s.history.map Event.vertex
      · simp only [proposal,if_pos avail,birth,same_history_parents M x y _ H old agree u avail.1 avail.2.2]
      · simp only [proposal,if_neg avail]
    have win : winner M T x s=winner M T y s := by simp [winner,cal]
    cases hx : next M T blocked x s with
    | none =>
      have n : winner M T x s=none := by
        cases hn : winner M T x s with
        | none => rfl
        | some w => simp [next,hn] at hx
      have ny : next M T blocked y s=none := by simp [next,←win,n]
      simp only [bundles,hx,ny]
    | some q =>
      have props := scheduled_properties M T blocked x s hx
      have served : q.source.vertex ∈ labels H := List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨q.source,preceding_source M s (by simp [bs,bundles,hx]),rfl⟩)
      have hy : next M T blocked y s=some q := by
        cases wx : winner M T x s with
        | none => simp [next,wx] at hx
        | some w =>
          simp [next,wx] at hx
          subst q
          simp [next,←win,wx,score,same_history_parents M x y _ H old agree _ props.1 props.2.2.1,
            same_source_row M g x y H agree _ props.1 served]
      have ar : ∀ i ∈ readEdges M ((bundles M T blocked x f (appendBundle M s q)).foldl (appendBundle M)
          (appendBundle M s q)).history,x i=y i := by simpa only [bundles,hx,List.foldl_cons] using agree
      simp only [bundles,hx,hy,ih _ ar]

/-- Forced lower record: fixing all its address/value pairs characterizes
    its fiber in the unforced product coordinates. -/
theorem lower_record_fiber (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (e : Sym2 V) (x y : Edges V) (f : ℕ) (s : State V C) :
    let run := fun z : Edges V => bundles M T blocked (Function.update z e false) f s
    let J := (readEdges M (((run x).foldl (appendBundle M) s).history)).erase e
    (run y = run x ∧ ∀ i∈J,y i=x i) ↔ ∀ i∈J,y i=x i := by
  dsimp only
  constructor
  · exact And.right
  · intro same
    refine ⟨Eq.symm (completed_history_cylinder M g T blocked _ _ f s ?_),same⟩
    intro i hi
    by_cases hit : i=e
    · subst i; simp
    · simp only [Function.update_of_ne hit]
      exact (same i (mem_erase.mpr ⟨hit,hi⟩)).symm

end GTAll.Service
