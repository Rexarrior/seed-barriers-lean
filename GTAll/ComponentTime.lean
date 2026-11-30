import GTAll.RootMoment
import GTAll.EntryField

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def fullState (M : Model V C) (order : List (C × V)) (y : Edges V) (t : ℝ) :=
  let N := Fintype.card V
  let s := initial order ∅
  (bundles (through (withCaps M N (N+1)) t) ∅ ∅ y (N+1) s).foldl (appendBundle M) s

/-- The manuscript's field with its exact unseeded component set, at the full
    physical deadline, before multiplying by the fixed seed mask. -/
noncomputable def originalField (M : Model V C) (order : List (C × V)) (y : Edges V) (t p α : ℝ) :=
  let n := (M.slow∩labels (fullHistory M order y t)).card
  α*∑ c∈univ \ (initial order (∅ : Finset C)).seen,(members M c).card *
    normalizedEntry p (members M c).card n (if c∈(fullState M order y t).seen then 1 else 0)

omit [Fintype C] in
theorem seen_has_member (M : Model V C) (g : Geometry M) (order : List (C × V))
    (fixed : ∀ a∈order,M.component a.2=some a.1) (T : Finset V) (blocked : Finset C)
    (y : Edges V) (f : ℕ) :
    let s := initial order blocked
    let state := (bundles M T blocked y f s).foldl (appendBundle M) s
    ∀ c∈state.seen,∃ v∈labels state.history,M.component v=some c := by
  let P (s : State V C) := ∀ c∈s.seen,∃ v∈labels s.history,M.component v=some c
  have loop (j : ℕ) (s : State V C) (old : P s) : P ((bundles M T blocked y j s).foldl (appendBundle M) s) := by
    induction j generalizing s with
    | zero => exact old
    | succ j ih =>
      cases chosen : next M T blocked y s with
      | none => simpa [bundles,chosen] using old
      | some q =>
        simp only [bundles,chosen,List.foldl_cons]
        apply ih
        intro c hc
        rcases mem_union.mp hc with prev | new
        · obtain ⟨v,hv,comp⟩ := old c prev
          obtain ⟨ev,hh,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          exact ⟨v,List.mem_toFinset.mpr (List.mem_map.mpr ⟨ev,List.mem_append_left _ hh,eq⟩),comp⟩
        · obtain ⟨⟨d,v⟩,hit,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp new)
          obtain rfl := eq
          have root := entering_contact _ _ _ _ _ _ ((scheduled_properties M T blocked y s chosen).2.2.2.2.2.2.1 ▸ hit)
          have entry : (⟨v,q.source.time,q.source.score+1⟩:Event V)∈expand M.walk q.source.time q.source.score q.hits :=
            List.mem_flatMap.mpr ⟨(d,v),hit,List.mem_map.mpr ⟨v,(g.walk_mem _ _ _).mpr root.1,rfl⟩⟩
          exact ⟨v,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ entry),rfl⟩),root.1⟩
  apply loop
  intro c hc
  obtain ⟨a,remain,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  exact ⟨a.2,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨a,remain,rfl⟩,rfl⟩),
    eq ▸ fixed a (List.mem_filter.mp remain).1⟩

omit [Fintype C] in
theorem full_seen_iff (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (y : Edges V) (t : ℝ) (c : C) :
    c∈(fullState M order y t).seen ↔ ∃ v∈labels (fullHistory M order y t),M.component v=some c := by
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  let s := initial order (∅ : Finset C)
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  constructor
  · exact seen_has_member A ga order fixed ∅ ∅ y _ c
  · rintro ⟨v,hv,comp⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact (valid_prefix A ga ∅ ∅ y (Fintype.card V+1) s (initial_valid A order ∅ unique fixed)
      _ List.prefix_rfl).seen a ha c comp

omit [Fintype C] in
theorem seen_mono (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (x y : Edges V) (incl : ∀ e,x e=true → y e=true) (t : ℝ) (nn : 0≤t) :
    (fullState M order x t).seen ⊆ (fullState M order y t).seen := by
  intro c hc
  obtain ⟨v,hv,comp⟩ := (full_seen_iff M g order unique fixed x t c).mp hc
  exact (full_seen_iff M g order unique fixed y t c).mpr
    ⟨v,full_edge_monotone M g order unique fixed complete delay positive x y incl t nn hv,comp⟩

end GTAll.Service
