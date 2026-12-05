import GTAll.QuenchedActualQueryRows
import GTAll.QuenchedServedProvenance
import GTAll.QuenchedCachedEdgeTree
namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open scoped Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Original capped exploration at fixed private data. A failed mask or
initial overflow requires no reads. The empty cache is populated only
from the queried original unordered edges. -/
noncomputable def originalCappedTree (M : Model V C) (order : List (C×V)) (pass : Bool) :
    Tree ↥(randomEdges M.slow) (Option (State V C)) :=
  if pass then cacheTree (cappedHistoryTree M ∅ ∅ M.massCap M.serviceCap M.serviceCap (initial order ∅)) ∅ (fun _ => false)
  else .stop none

/-- A witness for every individual read, including an abort branch. The
first alternative represents the original time-zero component traversal. -/
theorem queried_endpoint_witness (M : Model V C) (g : Geometry M) (order : List (C×V))
    (pass : Bool) (b : Bits ↥(randomEdges M.slow)) {i : ↥(randomEdges M.slow)}
    (hit : i∈((originalCappedTree M order pass).run b).1) :
    pass=true ∧ ∃ v∈i.val,
      (∃ c,(c,v)∈order) ∨
      (v∈M.slow ∧ v∈sources M order (∅,∅) (liftFree (randomEdges M.slow) b)) ∨
      ∃ c,M.component v=some c ∧ enters (simulation M order (∅,∅) (liftFree (randomEdges M.slow) b)) c := by
  cases pass with
  | false => simp [originalCappedTree,Tree.run] at hit
  | true =>
    refine ⟨rfl,?_⟩
    let I := randomEdges M.slow
    let x := liftFree I b
    let z := initial order (∅:Finset C)
    let Q := bundles M ∅ ∅ x M.serviceCap z
    let T := cappedHistoryTree M ∅ ∅ M.massCap M.serviceCap M.serviceCap z
    have clean := cache_exact T ∅ (fun _ => false) b (by simp)
    have used : i∈(T.run b).1 := by
      change i∈((cacheTree T ∅ (fun _ => false)).run b).1 at hit
      simpa only [clean,sdiff_empty] using hit
    have addr := actual_query_rows M ∅ ∅ b M.massCap M.serviceCap M.serviceCap z used
    obtain ⟨v,hv,edge⟩ := (mem_filter.mp addr).2
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    refine ⟨e.vertex,edge,?_⟩
    have exterior0 (b' : Edges V) : GTAll.Energy.exterior (∅ : Finset (Sym2 V)) b'=b' := by
      funext i; simp [GTAll.Energy.exterior,splice]
    have trace : simulation M order (∅,∅) x=Q := by simp [Q,z,simulation,removed,incident,exterior0]
    rcases final_history_origins M g z Q he with ini|src|entered
    · obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp ini
      exact Or.inl ⟨pair.1,(List.mem_filter.mp mem).1⟩
    · right; left
      exact ⟨original_bundle_sources_slow M ∅ ∅ x M.serviceCap z src,
        by change e.vertex∈labels ((simulation M order (∅,∅) x).map Bundle.source)
           rw [trace]
           exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,src,rfl⟩)⟩
    · exact Or.inr (Or.inr (by simpa only [x,←trace] using entered))

theorem original_tree_reads_once (M : Model V C) (order : List (C×V)) (pass : Bool) :
    noRepeatedRead ∅ (originalCappedTree M order pass) := by
  cases pass with
  | false => trivial
  | true => exact cache_reads_once _ _ _
end GTAll.Service
