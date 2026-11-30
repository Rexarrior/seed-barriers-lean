import GTAll.ServiceGraph
import GTAll.ServiceEntryBound
namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
private theorem appended_origins (M : Model V C) (g : Geometry M) (s : State V C) (q : Bundle V C)
    {e : Event V} (mem : e∈(appendBundle M s q).history) :
    e∈s.history ∨ e=q.source ∨ ∃ c v,(c,v)∈q.hits ∧ M.component e.vertex=some c := by
  change e∈s.history ++ q.source :: expand M.walk q.source.time q.source.score q.hits at mem
  rcases List.mem_append.mp mem with old|n
  · exact Or.inl old
  rcases List.mem_cons.mp n with first|later
  · exact Or.inr (Or.inl first)
  obtain ⟨⟨c,v⟩,entered,ne⟩ := List.mem_flatMap.mp later
  obtain ⟨u,walk,rfl⟩ := List.mem_map.mp ne
  exact Or.inr (Or.inr ⟨c,v,entered,(g.walk_mem c v u).mp walk⟩)

omit [Fintype V] in
/-- A served vertex in the final capped ledger comes from the time-zero
history, an actual outside service, or a component actually entered by
one of those services. This includes vertices of an overshooting bundle. -/
theorem final_history_origins (M : Model V C) (g : Geometry M) (s : State V C) (qs : List (Bundle V C))
    {e : Event V} (mem : e∈(qs.foldl (appendBundle M) s).history) :
    e∈s.history ∨ e∈qs.map Bundle.source ∨ ∃ c,M.component e.vertex=some c ∧ enters qs c := by
  induction qs generalizing s with
  | nil => exact Or.inl mem
  | cons q qs ih =>
    rcases ih (appendBundle M s q) mem with first|rest|⟨c,comp,v,hs,u,h⟩
    · rcases appended_origins M g s q first with ini|source|⟨c,u,hit,comp⟩
      · exact Or.inl ini
      · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl source)))
      · exact Or.inr (Or.inr ⟨c,comp,q,List.mem_cons_self,u,hit⟩)
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ rest))
    · exact Or.inr (Or.inr ⟨c,comp,v,List.mem_cons_of_mem _ hs,u,h⟩)

theorem original_bundle_sources_slow (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) {e : Event V} (mem : e∈(bundles M T blocked b f s).map Bundle.source) :
    e.vertex∈M.slow := by
  induction f generalizing s with
  | zero => simp [bundles] at mem
  | succ f ih =>
    cases pick : next M T blocked b s with
    | none => simp [bundles,pick] at mem
    | some q =>
      simp only [bundles,pick,List.map_cons,List.mem_cons] at mem
      rcases mem with rfl|old
      · exact (scheduled_properties M T blocked b s pick).1
      · exact ih _ old
end GTAll.Service
