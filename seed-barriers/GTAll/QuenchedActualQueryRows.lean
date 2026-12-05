import GTAll.QuenchedPhysicalCapTree
namespace GTAll.Service
open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
open scoped Classical

private theorem row_mono (L : Finset V) {D E : Finset V} (h : D⊆E) : rowAddresses L D⊆rowAddresses L E := by
  intro a ha
  obtain ⟨u,hu,edge⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,u,h hu,edge⟩

private theorem rows_before_finish (M : Model V C) (s : State V C) (qs : List (Bundle V C)) :
    rowAddresses M.slow (labels s.history)⊆rowAddresses M.slow (labels ((qs.foldl (appendBundle M) s).history)) := by
  apply row_mono
  intro u hu
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,(history_grows M s qs).subset he,rfl⟩)

/-- Each tested original bit has an endpoint in the physical capped
history, even on abort. Caching preserves the output and queried set. -/
theorem actual_query_rows (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Bits ↥(randomEdges M.slow)) (cap K f : ℕ) (s : State V C) :
    let x := liftFree (randomEdges M.slow) b
    let final := (bundles M T blocked x f s).foldl (appendBundle M) s
    ((cappedHistoryTree M T blocked cap K f s).run b).1 ⊆ rowAddresses M.slow (labels final.history) := by
  induction f generalizing s with
  | zero =>
    intro x final
    rw [cappedHistoryTree]
    split <;> exact empty_subset _
  | succ f ih =>
    intro x final
    have prior : rowAddresses M.slow (labels s.history) ⊆ rowAddresses M.slow (labels final.history) :=
      rows_before_finish M s _
    rw [cappedHistoryTree]
    split
    · exact empty_subset _
    · split
      · simp only [continue_run,due_query_exact,Tree.run,union_empty]
        exact prior
      · rw [continue_run]
        have both := original_query_step_value M T blocked s b
        rw [both.1]
        cases hw : winner M T x s with
        | none =>
          have h : next M T blocked (liftFree (randomEdges M.slow) b) s=none := by
            change next M T blocked x s=none
            simp only [next,hw]
            rfl
          have reads : ((physicalQueryStep M T blocked s).run b).1⊆rowAddresses M.slow (labels s.history) := by
            simpa only [show winner M T (liftFree (randomEdges M.slow) b) s=none from hw] using both.2
          simpa only [h,Tree.run,union_empty] using reads.trans prior
        | some winnerSlot =>
          let w := ofLex winnerSlot
          let a : Bundle V C := ⟨⟨w.2,w.1,score M.seed M.threshold x s.history w.2⟩,
            contacts M.component w.2 x blocked M.scan s.seen⟩
          have h : next M T blocked x s=some a := by simp only [next,hw]; rfl
          have h' : next M T blocked (liftFree (randomEdges M.slow) b) s=some a := h
          have reads : ((physicalQueryStep M T blocked s).run b).1⊆rowAddresses M.slow (insert w.2 (labels s.history)) := by
            simpa only [show winner M T (liftFree (randomEdges M.slow) b) s=some winnerSlot from hw] using both.2
          have member : a.source∈final.history :=
            preceding_source M s (pre:=bundles M T blocked x (f+1) s) (by simp [bundles,h])
          have old : labels s.history⊆labels final.history := by
            intro v hv
            obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,(history_grows M s _).subset he,rfl⟩)
          have all : insert w.2 (labels s.history)⊆labels final.history := insert_subset
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.source,member,rfl⟩)) old
          simp only [h']
          apply union_subset (reads.trans (row_mono _ all))
          simpa only [final,bundles,h,List.foldl_cons] using ih (appendBundle M s a)
end GTAll.Service
