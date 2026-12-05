import GTAll.QuenchedOriginalOutsideSurvival
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks
open scoped Classical
variable {n : ℕ}
local instance (priority := 2000) passageClosureEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1100000

/-- For every original edge realization the only possible discrepancy between
the early physical queue survival and terminal activation is charged to
one of the manuscript's two events: intermediate final size, or the actual
outside process reaching f with a small total serviced mass. -/
theorem original_terminal_queue_disagreement {N : ℕ} (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (x : Address N (Fin n) → Bool) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : ((graph x).induce {v | r v=1}).ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (f m target : ℕ) (room : f≤n) (apart : f+(univ.filter (fun v => r v=1)).card<target)
    (fill : PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) :
    let H := (graph x).induce {v | r v=1}
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let s := initial order (∅ : Finset H.ConnectedComponent)
    let D := randomEdges M.slow
    let free (e : ↥D) := x (.inl e.val)
    let word := earlyGraphWord r H S delay ord scan walk f (Sum.elim free fill)
    let Q := hybridQueue M.slow M.seed M.threshold (fun c => (members M c).card) s.seen (Fintype.card (Fin n)) f
      (wordColumns M word) (wordMarks word)
    let qs := bundles M ∅ ∅ (liftFree D free) f s
    let A := closure (graph x) r S
    (¬((∀ j≤f,0<Q j) ↔ target≤A.card)) →
      (m<A.card ∧ A.card<target) ∨ (qs.length=f ∧ (qs.foldl (appendBundle M) s).history.length≤m) := by
  intro H M order s D free word Q qs A diff
  let raw (e : Sym2 (Fin n)) := x (.inl e)
  let all := bundles M ∅ ∅ raw (n+1) s
  have geo : Geometry M := labelled_service_geometry r H S delay scan walk n (n+1) none
  have uniq := graph_initial_nodup r H S _ (labelOrder_unique ord)
  have fixed : ∀ a∈order,M.component a.2=some a.1 := fun a h => ((graph_initial_mem r H S _ _ _).mp h).2.1
  have surv : (∀ j≤f,0<Q j) ↔ f<(M.slow∩A).card :=
    original_word_survival_equals_outside_closure r positive x S delay delay0 ord scan walk f room fill
  have no : A.card<target := by
    by_contra! hit
    exact diff ⟨fun _ => hit,fun _ => surv.mpr (terminal_forces_outside_count (graph x) r positive S apart hit)⟩
  have live : f<(M.slow∩A).card := by
    apply surv.mp
    by_contra hn
    exact diff ⟨fun h => (hn h).elim,fun h => (not_le_of_gt no h).elim⟩
  by_cases big : m<A.card
  · exact Or.inl ⟨big,no⟩
  · right
    have endId : labels ((all.foldl (appendBundle M) s).history)=A :=
      original_terminal_history_eq_closure r positive x S delay delay0 ord scan walk
    obtain ⟨count,who⟩ := capped_source_count M geo order uniq fixed raw
    change (upperSources M order raw).card=(all.foldl (appendBundle M) s).services at count
    change M.slow∩labels ((all.foldl (appendBundle M) s).history)=upperSources M order raw at who
    rw [endId] at who
    rw [final_service_count] at count
    change (upperSources M order raw).card=0+all.length at count
    rw [who,count,zero_add] at live
    have cut : qs=all.take f := (bundles_on_original_coordinates M geo ∅ ∅ (liftFree D free) raw
      (fun e he => by simp [liftFree,free,raw,show e∈D from he]) f s).trans (trace_cut_fuel M ∅ ∅ raw s (n+1) f (by omega))
    constructor
    · rw [cut,List.length_take,min_eq_left live.le]
    · have hp : qs<+:all := cut ▸ List.take_prefix f all
      have good := valid_prefix M geo ∅ ∅ raw (n+1) s (initial_valid M order ∅ uniq fixed) qs hp
      obtain ⟨tail,hist⟩ := hp
      have pre : (qs.foldl (appendBundle M) s).history <+: (all.foldl (appendBundle M) s).history := by
        rw [←hist,List.foldl_append]; exact history_grows _ _ _
      have upper := (pre.length_le)
      have last := valid_prefix M geo ∅ ∅ raw (n+1) s (initial_valid M order ∅ uniq fixed) all List.prefix_rfl
      have actualSize : (all.foldl (appendBundle M) s).history.length=A.card := by
        rw [←endId,labels,List.toFinset_card_of_nodup last.unique,List.length_map]
      exact upper.trans (actualSize ▸ le_of_not_gt big)
end GTAll.Service
