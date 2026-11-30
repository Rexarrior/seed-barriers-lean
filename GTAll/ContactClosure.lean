import GTAll.CalendarClosure

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] [LinearOrder V] in
/-- A present edge from the serving source to an unseen unblocked component
    always selects an actual first root of that component in this contact scan. -/
theorem contact_scan_covers (comp : V → Option C) (u : V) (b : Edges V) (T : Finset C)
    (scan : List V) (seen : Finset C) (v : V) (c : C) (hv : v∈scan) (ordinary : comp v=some c)
    (edge : b s(u,v)=true) (allowed : c∉T) (fresh : c∉seen) :
    ∃ w,(c,w)∈contacts comp u b T scan seen := by
  induction scan generalizing seen with
  | nil => simp at hv
  | cons x xs ih =>
    cases cx : comp x with
    | none =>
      have hx : v≠x := by rintro rfl; rw [cx] at ordinary; contradiction
      simpa [contacts,cx] using ih seen ((List.mem_cons.mp hv).resolve_left hx) fresh
    | some d =>
      simp only [contacts,cx]
      split
      · rename_i hit
        by_cases eq : d=c
        · subst d; exact ⟨x,List.mem_cons_self⟩
        · have hx : v≠x := by rintro rfl; exact eq (Option.some.inj (cx.symm.trans ordinary))
          obtain ⟨w,hw⟩ := ih (insert d seen) ((List.mem_cons.mp hv).resolve_left hx)
            (by simp [fresh,Ne.symm eq])
          exact ⟨w,List.mem_cons_of_mem _ hw⟩
      · rename_i miss
        have hx : v≠x := by
          rintro rfl
          have dc := Option.some.inj (cx.symm.trans ordinary)
          subst d
          exact miss ⟨allowed,fresh,edge⟩
        exact ih seen ((List.mem_cons.mp hv).resolve_left hx) fresh

def ClosedState (M : Model V C) (b : Edges V) (s : State V C) : Prop :=
  (∀ c∈s.seen,∀ v,M.component v=some c → v∈labels s.history) ∧
  ∀ e∈s.history,e.vertex∈M.slow → ∀ w∈M.scan,∀ c,M.component w=some c → b s(e.vertex,w)=true → c∈s.seen

omit [Fintype V] in
theorem initial_closed (M : Model V C) (order : List (C × V)) (b : Edges V)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (g : Geometry M) : ClosedState M b (initial order ∅) := by
  constructor
  · intro c hc v hv
    obtain ⟨a,haan,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    have ha := (List.mem_filter.mp haan).1
    obtain rfl := eq
    have tv := complete a ha v hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨⟨v,0,0⟩,List.mem_map.mpr ⟨(a.1,v),List.mem_filter.mpr ⟨tv,by simp⟩,rfl⟩,rfl⟩)
  · intro e he slow
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have comp := fixed a (List.mem_filter.mp ha).1
    rw [g.slow _ slow] at comp
    contradiction

theorem preserve_closed (M : Model V C) (g : Geometry M) (T : Finset V) (b : Edges V)
    (s : State V C) (old : ClosedState M b s)
    {q : Bundle V C} (take : next M T ∅ b s=some q) : ClosedState M b (appendBundle M s q) := by
  have h := scheduled_properties M T ∅ b s take
  have hits := h.2.2.2.2.2.2.1
  constructor
  · intro c hc v hv
    rcases mem_union.mp hc with seen | new
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (old.1 c seen v hv))
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_append_left _ he,eq⟩)
    · obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp new)
      obtain rfl := eq
      have enter : (⟨v,q.source.time,q.source.score+1⟩:Event V) ∈ expand M.walk q.source.time q.source.score q.hits :=
        List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨v,(g.walk_mem _ _ _).mpr hv,rfl⟩⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ enter),rfl⟩)
  · intro e he slow w hw c hc edge
    rcases List.mem_append.mp he with prev | now
    · exact mem_union_left _ (old.2 e prev slow w hw c hc edge)
    rcases List.mem_cons.mp now with rfl | ordinary
    · by_cases seen : c∈s.seen
      · exact mem_union_left _ seen
      · obtain ⟨a,ha⟩ := contact_scan_covers M.component _ b ∅ M.scan s.seen w c hw hc edge (by simp) seen
        exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(c,a),hits ▸ ha,rfl⟩))
    · obtain ⟨a,hit,inside⟩ := List.mem_flatMap.mp ordinary
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp inside
      have yes := (g.walk_mem _ _ _).mp hv
      rw [g.slow _ slow] at yes
      contradiction

theorem final_closed (M : Model V C) (g : Geometry M) (T : Finset V) (b : Edges V) (f : ℕ)
    (s : State V C) (old : ClosedState M b s) :
    ClosedState M b ((bundles M T ∅ b f s).foldl (appendBundle M) s) := by
  induction f generalizing s with
  | zero => exact old
  | succ f ih =>
    rw [bundles]
    split
    · exact old
    · rename_i q chosen
      exact ih _ (preserve_closed M g T b s old chosen)

theorem component_due (M : Model V C) (g : Geometry M) (order : List (C × V))
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (b : Edges V) (t : ℝ) (u w v : V) (c : C) (slow : u∈M.slow)
    (served : ServedBy M order b t u) (scanned : w∈M.scan) (hit : b s(u,w)=true)
    (root : M.component w=some c) (inside : M.component v=some c) :
    ServedBy M order b t v := by
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have closed := final_closed A ga ∅ b (Fintype.card V+1) _ (initial_closed A order b fixed complete ga)
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp served)
  subst u
  exact closed.1 c (closed.2 e he slow w scanned c root hit) v inside

end GTAll.Service
