import GTAll.ContactClosure
import GTAll.DeadlinePhysicalCalendar

namespace GTAll.Service
open Finset
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- At the start of the outside service, preserve the true undirected
edge to every previously unentered component. Already entered cells
are freely padded at the original outside rank. -/
noncomputable def physicalUColumn (M : Model V C) (b : Edges V) (pad : ℕ → V → Bool)
    (s : State V C) (q : Bundle V C) (v : V) :=
  match M.component v with
  | none => pad s.services v
  | some c => if c∈s.seen then pad s.services v else b s(q.source.vertex,v)

noncomputable def physicalUColumns (M : Model V C) (b : Edges V) (pad : ℕ → V → Bool) :
    ℕ → State V C → List (V → Bool)
  | 0,_ => []
  | k+1,s => match next M ∅ ∅ b s with
    | none => []
    | some q => physicalUColumn M b pad s q :: physicalUColumns M b pad k (appendBundle M s q)

private theorem entry_step (M : Model V C) (b : Edges V) (pad : ℕ → V → Bool)
    (s : State V C) {q : Bundle V C} (take : next M ∅ ∅ b s=some q)
    (scan : ∀ v,v∈M.scan) (c : C) :
    c∈(appendBundle M s q).seen ↔ c∈s.seen ∨
      ∃ v,M.component v=some c ∧ physicalUColumn M b pad s q v=true := by
  have actual := (scheduled_properties M ∅ ∅ b s take).2.2.2.2.2.2.1
  by_cases old : c∈s.seen
  · simp [appendBundle,old]
  · simp only [appendBundle,mem_union,old,false_or,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨⟨d,v⟩,mem,eq⟩
      change d=c at eq
      subst d
      obtain ⟨member,edge,_⟩ := entering_contact M.component q.source.vertex b ∅ M.scan s.seen (actual ▸ mem)
      exact ⟨v,member,by simp [physicalUColumn,member,old,edge]⟩
    · rintro ⟨v,member,bit⟩
      have edge : b s(q.source.vertex,v)=true := by simpa [physicalUColumn,member,old] using bit
      obtain ⟨w,hit⟩ := contact_scan_covers M.component q.source.vertex b ∅ M.scan s.seen v c
        (scan v) member edge (by simp) old
      exact ⟨(c,w),actual ▸ hit,rfl⟩

/-- Physical component entry at each actual checkpoint is exactly the
initial entry flag or a hit in the finite completed U-prefix. Includes
all births caused by the last outside service, for every padding tape. -/
theorem physical_completed_component_entry (M : Model V C) (b : Edges V) (pad : ℕ → V → Bool)
    (f : ℕ) (s : State V C) (scan : ∀ v,v∈M.scan) (c : C) :
    c∈((bundles M ∅ ∅ b f s).foldl (appendBundle M) s).seen ↔ c∈s.seen ∨
      ∃ row∈physicalUColumns M b pad f s,∃ v,M.component v=some c ∧ row v=true := by
  induction f generalizing s with
  | zero => simp [bundles,physicalUColumns]
  | succ f ih =>
    cases take : next M ∅ ∅ b s with
    | none => simp [bundles,physicalUColumns,take]
    | some q =>
      simp only [bundles,physicalUColumns,take,List.foldl_cons,List.mem_cons]
      rw [ih,entry_step M b pad s take scan c]
      constructor
      · rintro ((old | hit) | later)
        · exact Or.inl old
        · exact Or.inr ⟨_,Or.inl rfl,hit⟩
        · obtain ⟨row,mem,hit⟩ := later
          exact Or.inr ⟨row,Or.inr mem,hit⟩
      · rintro (old | ⟨row,eq | later,hit⟩)
        · exact Or.inl (Or.inl old)
        · subst row; exact Or.inl (Or.inr hit)
        · exact Or.inr ⟨row,later,hit⟩

/-- All shorter U-prefixes use the same original bits and exact
padding values as the longer run. There is one row per actual outside
service, including the row of the final component-complete checkpoint. -/
theorem physical_completed_columns_prefix (M : Model V C) (b : Edges V) (pad : ℕ → V → Bool)
    (f k : ℕ) (s : State V C) (inside : k≤f) :
    physicalUColumns M b pad k s=(physicalUColumns M b pad f s).take k ∧
    (physicalUColumns M b pad k s).length=(bundles M ∅ ∅ b k s).length := by
  induction k generalizing f s with
  | zero => simp [physicalUColumns,bundles]
  | succ k ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases step : next M ∅ ∅ b s with
      | none => simp [physicalUColumns,bundles,step]
      | some q =>
        have sub := ih f (appendBundle M s q) (by omega)
        simp only [physicalUColumns,bundles,step,List.take_succ_cons,List.length_cons]
        exact ⟨congrArg _ sub.1,congrArg Nat.succ sub.2⟩

end GTAll.Service
