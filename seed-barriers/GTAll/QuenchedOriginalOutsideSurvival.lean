import GTAll.QuenchedOriginalTerminalHistory
import GTAll.QuenchedPhysicalSurvivalEquivalence
import GTAll.QueueFullGraphWord
import GTAll.CountedSources
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Marks GTAll.Revealment
open scoped Classical
variable {n : ℕ}
local instance (priority := 2000) outsideSurvivalEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1200000

/-- On the same complete original graph, true positivity of the filled early
queue at all ranks through f is precisely the event that the actual bootstrap
closure contains more than f outside vertices. No late comparison needed. -/
theorem original_word_survival_equals_outside_closure {N : ℕ} (r : Fin n → ℕ) (positive : ∀ v,0<r v)
    (x : Address N (Fin n) → Bool) (S : Finset (Fin n)) (delay : Fin n → ℝ) (delay0 : ∀ v,0≤delay v)
    (ord scan : Equiv.Perm (Fin n)) (walk : ((graph x).induce {v | r v=1}).ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (f : ℕ) (room : f≤n) (fill : PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool) :
    let H := (graph x).induce {v | r v=1}
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let s := initial order (∅ : Finset H.ConnectedComponent)
    let D := randomEdges M.slow
    let word := earlyGraphWord r H S delay ord scan walk f (Sum.elim (fun e : ↥D => x (.inl e.val)) fill)
    let Q := hybridQueue M.slow M.seed M.threshold (fun c => (members M c).card) s.seen (Fintype.card (Fin n)) f
      (wordColumns M word) (wordMarks word)
    (∀ j≤f,0<Q j) ↔ f<(M.slow∩closure (graph x) r S).card := by
  intro H M order s D word Q
  let raw (e : Sym2 (Fin n)) := x (.inl e)
  let b := liftFree D (fun e => raw e.val)
  let qs (k : ℕ) := bundles M ∅ ∅ raw k s
  have geo : Geometry M := labelled_service_geometry r H S delay scan walk n (n+1) none
  have uniq := graph_initial_nodup r H S _ (labelOrder_unique ord)
  have fixed : ∀ a∈order,M.component a.2=some a.1 := fun a h => ((graph_initial_mem r H S _ _ _).mp h).2.1
  have whole : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order := fun a ha v hv =>
    (graph_initial_mem r H S _ v a.1).mpr ⟨labelOrder_covers _ _,hv,((graph_initial_mem r H S _ _ _).mp ha).2.2⟩
  have part (v : Fin n) (off : M.component v=none) : v∈M.slow := by
    have ok := positive v
    by_cases one : r v=1
    · simp [M,graphModel,ordinaryComponent,one] at off
    · exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have surv := original_word_survival_iff M geo part (fun v _ => positive v) order uniq fixed whole (labelOrder_covers scan) b f
    rfl (by simp [M,graphModel]) (show f+1≤n+1 by omega) fill
  have same : bundles M ∅ ∅ b (f+1) s=qs (f+1) := bundles_on_original_coordinates M geo ∅ ∅ b raw
    (fun e he => by simp [b,liftFree,show e∈D from he]) (f+1) s
  have endId : labels (((qs (n+1)).foldl (appendBundle M) s).history)=closure (graph x) r S :=
    original_terminal_history_eq_closure r positive x S delay delay0 ord scan walk
  have cnt := capped_source_count M geo order uniq fixed raw
  obtain ⟨h₁,h₂⟩ := cnt
  change (upperSources M order raw).card=((qs (n+1)).foldl (appendBundle M) s).services at h₁
  change M.slow∩labels (((qs (n+1)).foldl (appendBundle M) s).history)=upperSources M order raw at h₂
  rw [endId] at h₂
  rw [final_service_count] at h₁
  change (upperSources M order raw).card=0+(qs (n+1)).length at h₁
  rw [zero_add] at h₁
  change (∀ j≤f,0<Q j) ↔ _
  apply Iff.trans (show (∀ j≤f,0<Q j) ↔ (bundles M ∅ ∅ b (f+1) s).length=f+1 from surv)
  rw [same,h₂,h₁]
  have cut : qs (f+1)=(qs (n+1)).take (f+1) := trace_cut_fuel M ∅ ∅ raw s (n+1) (f+1) (by omega)
  rw [cut,List.length_take]
  omega

/-- If the terminal goal exceeds f plus all threshold-one labels, reaching
the goal forces the true outside queue to survive through f. -/
theorem terminal_forces_outside_count (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n → ℕ) (positive : ∀ v,0<r v) (S : Finset (Fin n)) {f b : ℕ}
    (apart : f+(univ.filter (fun v => r v=1)).card<b) (hit : b≤(closure G r S).card) :
    f<((univ.filter (fun v => 2≤r v))∩closure G r S).card := by
  let A := closure G r S
  let L := univ.filter (fun v => 2≤r v)
  have sub : A \ L⊆univ.filter (fun v => r v=1) := by
    intro v hv
    have off := (mem_sdiff.mp hv).2
    have pos := positive v
    exact mem_filter.mpr ⟨mem_univ _,by by_contra no; exact off (mem_filter.mpr ⟨mem_univ _,by omega⟩)⟩
  have split := card_inter_add_card_sdiff A L
  rw [inter_comm A L] at split
  change b≤A.card at hit
  change f<(L∩A).card
  have cost := card_le_card sub
  omega
end GTAll.Service
