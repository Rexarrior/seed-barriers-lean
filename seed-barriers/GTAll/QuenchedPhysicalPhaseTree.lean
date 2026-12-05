import GTAll.QuenchedCachedServiceWitness
import GTAll.ComponentTime
import GTAll.SuccessfulCounts
import GTAll.PhaseEnergy
namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- On the manuscript's successful full path, the cached tree returns the
original state at the physical deadline, including all component entries. -/
theorem successful_tree_full_state (M : Model V C) (g : Geometry M) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t∈order,M.component t.2=some t.1)
    (b : Bits ↥(randomEdges M.slow)) (τ : ℝ) (deadline : M.deadline=some τ)
    (ok : ¬crossesCaps M order (liftFree (randomEdges M.slow) b) τ) :
    ((originalCappedTree M order true).run b).2=some (fullState M order (liftFree (randomEdges M.slow) b) τ) := by
  let x := liftFree (randomEdges M.slow) b
  let s := initial order (∅:Finset C)
  let qs := bundles M ∅ ∅ x M.serviceCap s
  let final := qs.foldl (appendBundle M) s
  have eq : final=fullState M order x τ :=
    congrArg (fun a => a.foldl (appendBundle M) s) (original_full_agreement M g order uniq fixed x τ deadline ok)
  have ids : labels final.history=labels (fullHistory M order x τ) := congrArg (fun a : State V C => labels a.history) eq
  have valid := valid_prefix M g ∅ ∅ x _ s (initial_valid M order ∅ uniq fixed) qs List.prefix_rfl
  have size : (labels final.history).card=final.history.length := by
    rw [labels,List.toFinset_card_of_nodup valid.unique,List.length_map]
  have safe : (labels final.history).card≤M.massCap ∧ (M.slow∩labels final.history).card<M.serviceCap := by
    rw [ids]
    exact ⟨not_lt.mp (fun h => ok (Or.inl h)),not_le.mp (fun h => ok (Or.inr h))⟩
  obtain ⟨outside,labelsEq⟩ := capped_source_count M g order uniq fixed x
  change (upperSources M order x).card=final.services at outside
  change M.slow∩labels final.history=upperSources M order x at labelsEq
  have service : final.services≤M.serviceCap := by rw [←outside,←labelsEq]; exact safe.2.le
  have physical := capped_tree_on_actual_success M ∅ ∅ b M.massCap M.serviceCap M.serviceCap s
    (size ▸ safe.1) service
  let T := cappedHistoryTree M ∅ ∅ M.massCap M.serviceCap M.serviceCap s
  have cache := cache_exact T ∅ (fun _ => false) b (by simp)
  change ((cacheTree T ∅ (fun _ => false)).run b).2=some _
  rw [cache]
  exact physical.trans (congrArg some eq)

variable [Fintype C]

noncomputable def statePhase (M : Model V C) (order : List (C×V)) (t w p α : ℝ) :
    Option (State V C) → ℂ
  | none => 1
  | some s => unitPhase t w (α*∑ c∈univ \ (initial order (∅:Finset C)).seen,(members M c).card*
      normalizedEntry p (members M c).card (M.slow∩labels s.history).card (if c∈s.seen then 1 else 0))

noncomputable def originalPhaseTree (M : Model V C) (order : List (C×V)) (pass : Bool) (t w p α : ℝ) :
    Tree ↥(randomEdges M.slow) ℂ :=
  (originalCappedTree M order pass).continueWith (fun s => .stop (statePhase M order t w p α s))

/-- Pointwise comparison on the original numerical delays and random
bits. A failing private mask has exact output one. On a passing mask
the only possible error is on crossing the two full physical caps. -/
theorem original_phase_tree_error (M : Model V C) (g : Geometry M) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ t∈order,M.component t.2=some t.1)
    (b : Bits ↥(randomEdges M.slow)) (τ : ℝ) (deadline : M.deadline=some τ)
    (pass : Bool) (t w p α : ℝ) :
    let x := liftFree (randomEdges M.slow) b
    let φ := if pass then unitPhase t w (originalField M order x τ p α) else 1
    let result := (originalPhaseTree M order pass t w p α).run b
    result.1=((originalCappedTree M order pass).run b).1 ∧ ‖result.2‖=1 ∧
      ‖φ-result.2‖^2 ≤ if pass=true ∧ crossesCaps M order x τ then 4 else 0 := by
  intro x φ result
  have unit (s : Option (State V C)) : ‖statePhase M order t w p α s‖=1 := by
    cases s <;> simp [statePhase,unitPhase,Complex.norm_exp]
  have id : result=(((originalCappedTree M order pass).run b).1,statePhase M order t w p α ((originalCappedTree M order pass).run b).2) := by
    simp only [result,originalPhaseTree,continue_run,Tree.run,union_empty]
  rw [id]
  refine ⟨rfl,unit _,?_⟩
  cases pass with
  | false => simp [φ,originalCappedTree,Tree.run,statePhase]
  | true =>
    by_cases cross : crossesCaps M order x τ
    · simp only [φ,if_true,eq_self,true_and,if_pos cross]
      have bound := norm_sub_le (unitPhase t w (originalField M order x τ p α))
        (statePhase M order t w p α ((originalCappedTree M order true).run b).2)
      rw [unit,show ‖unitPhase t w (originalField M order x τ p α)‖=1 by simp [unitPhase,Complex.norm_exp]] at bound
      exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq (by norm_num)
    · rw [successful_tree_full_state M g order uniq fixed b τ deadline cross]
      simp [φ,x,statePhase,originalField,fullHistory,fullState,cross]
end GTAll.Service
