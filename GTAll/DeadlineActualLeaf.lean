import GTAll.DeadlineLeafHorizon

namespace GTAll.Service
open Finset GTAll.Clocks
open Classical
variable {C : Type*} [DecidableEq C]
local instance (priority := 2000) actualLeafFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- On every realized original branch, reaching u physically forces that leaf
to have depth u. Its queue vector gives the true physical waiting counts at
each prefix before u, even though the policy was constructed at zero dates. -/
theorem reached_leaf_physical_queues {n : ℕ} (M : Model (Fin n) C) (g : Geometry M)
    (b : Edges (Fin n)) (order : List (C × Fin n)) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (nod : M.deadline=none) (u : ℕ) (d : Fin n → ℝ)
    (reached : (bundles (withDelay M d) ∅ ∅ b u (initial order ∅)).length=u) :
    let s := initial order ∅
    let p := graphCalendarPolicy M b n u (Function.Embedding.refl _) s
    let B := withDelay M d
    ∀ l : p.Leaf,d∈(p.branch l).2.occurs → (p.branch l).1=u ∧
      ∀ i : Fin (p.branch l).1,(p.branch l).2.queues i=(waitingSet B ∅ b
        ((bundles B ∅ ∅ b i.val s).foldl (appendBundle B) s)).card := by
  let s := initial order (∅ : Finset C)
  let e := Function.Embedding.refl (Fin n)
  let p := graphCalendarPolicy M b n u e s
  let B := withDelay M d
  have maxdepth : ∀ l : p.Leaf,plannedLabels (p.branch l).2 e<+:
      (bundles B ∅ ∅ b u s).map (fun q => q.source.vertex) → (p.branch l).1=u := by
    dsimp only [p]
    rw [←graph_policy_duration_free M d b n u e s]
    exact physical_leaf_depth_of_reached B b n u e s s (fun v _ _ => ⟨v,rfl⟩) rfl rfl rfl reached
  dsimp only
  intro l occurs
  have admiss := physical_policy_fits M b order u l
  have actual := original_initial_branch M g b order fixed nod (p.branch l).2 admiss d occurs
  have names := congrArg (List.map Prod.fst) actual
  simp only [List.map_map,Function.comp_def,calendar_labels] at names
  change (bundles B ∅ ∅ b (p.branch l).1 s).map _=plannedLabels (p.branch l).2 e at names
  have room := policy_depth_le_horizon M b n u e s l
  have sub : plannedLabels (p.branch l).2 e<+:(bundles B ∅ ∅ b u s).map (fun q => q.source.vertex) := by
    rw [←names,trace_cut_fuel B ∅ ∅ b s u (p.branch l).1 room]
    exact (List.take_prefix _ _).map _
  refine ⟨maxdepth l sub,?_⟩
  intro i
  have queues := calendar_queues_at_prefixes B b (p.branch l).2 e s s
    ((calendar_plan_ignores_delays M d b _ _ _).mpr admiss) rfl rfl rfl names i
  simpa only [←trace_cut_fuel B ∅ ∅ b s (p.branch l).1 i.val i.isLt.le] using queues

end GTAll.Service
