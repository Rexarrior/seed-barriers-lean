import GTAll.DeadlinePrefix
import GTAll.ServiceGraph
import Mathlib.Data.List.TakeWhile

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private theorem gate_unbounded_next (M : Model V C) (nod : M.deadline=none)
    (T : Finset V) (blocked : Finset C) (b : Edges V) (s : State V C) (τ : ℝ) :
    next (through M τ) T blocked b s=
      (next M T blocked b s).filter (fun q => decide (q.source.time≤τ)) := by
  unfold next winner through
  dsimp only
  split
  · cases w : first (calendar M.slow M.seed T M.threshold M.delay b s.history) with
    | none => simp
    | some a => by_cases h : (ofLex a).1≤τ <;> simp [nod,h,Option.filter]
  · simp

/-- Exact physical deadline projection, including a service whose timestamp
equals the deadline and every ordinary vertex served in its bundle. -/
theorem physical_deadline_takeWhile (M : Model V C) (nod : M.deadline=none)
    (T : Finset V) (blocked : Finset C) (b : Edges V) (f : ℕ) (s : State V C) (τ : ℝ) :
    bundles (through M τ) T blocked b f s =
      (bundles M T blocked b f s).takeWhile (fun q => decide (q.source.time≤τ)) := by
  induction f generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [bundles,gate_unbounded_next M nod]
    cases h : next M T blocked b s with
    | none => rfl
    | some q =>
      by_cases due : q.source.time≤τ
      · simp [Option.filter,due,List.takeWhile_cons]; exact ih _
      · simp [Option.filter,due,List.takeWhile_cons]

private theorem lower_prefix {α : Type*} (p : α → Bool) (l : List α) (k : ℕ)
    (room : k≤l.length) (ok : ∀ a∈l.take k,p a=true) : k≤(l.takeWhile p).length := by
  induction k generalizing l with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases l with
    | nil => simp at room
    | cons a l =>
      have yes := ok a (by simp)
      simp only [List.takeWhile_cons,yes,if_true,List.length_cons,Nat.succ_le_succ_iff]
      exact ih l (by simpa using room) (fun b hb => ok b (by simp [hb]))

private theorem upper_prefix {α : Type*} (p : α → Bool) (l : List α) (k : ℕ)
    (bad : ∃ a∈l.take k,p a=false) : (l.takeWhile p).length<k := by
  induction k generalizing l with
  | zero => simp at bad
  | succ k ih =>
    cases l with
    | nil => simp at bad
    | cons a l =>
      cases ha : p a with
      | false => simp [List.takeWhile_cons,ha]
      | true =>
        obtain ⟨b,hb,hno⟩ := bad
        have rest : b∈l.take k := by
          rcases List.mem_cons.mp (by simpa only [List.take_succ_cons] using hb) with eq|mem
          · subst b; simp [ha] at hno
          · exact mem
        simpa [List.takeWhile_cons,ha] using ih l ⟨b,rest,hno⟩

/-- Sufficient endpoint conditions for the two actual deadline counts.
Every hypothesis refers to the uncut discrete trace of the same input
graph and physical delays. No budget is imposed at the smaller mass cap. -/
theorem physical_deadline_counts (M : Model V C) (nod : M.deadline=none) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (f : ℕ) (s : State V C) (τ : ℝ) (l u K cap : ℕ)
    (init : s.services=0) (hu : u<K) :
    let qs := bundles M T blocked b f s
    let endState := (bundles (through M τ) T blocked b f s).foldl (appendBundle M) s
    l≤qs.length → (∀ q∈qs.take l,q.source.time≤τ) →
      (∃ q∈qs.take u,τ<q.source.time) →
      ((qs.take u).foldl (appendBundle M) s).history.length≤cap →
      l≤endState.services ∧ endState.services<u ∧ u<K ∧ endState.history.length≤cap := by
  dsimp only
  let qs := bundles M T blocked b f s
  let pred := fun q : Bundle V C => decide (q.source.time≤τ)
  intro room low high mass
  rw [physical_deadline_takeWhile M nod]
  change l≤((qs.takeWhile pred).foldl (appendBundle M) s).services ∧ _
  have first := lower_prefix pred qs l room (fun q h => decide_eq_true (low q h))
  obtain ⟨q,mem,late⟩ := high
  have last := upper_prefix pred qs u ⟨q,mem,decide_eq_false (not_le.mpr late)⟩
  have pre : qs.takeWhile pred <+: qs.take u := List.prefix_take_iff.mpr ⟨List.takeWhile_prefix pred,last.le⟩
  obtain ⟨tail,ht⟩ := pre
  change ((qs.take u).foldl (appendBundle M) s).history.length≤cap at mass
  rw [←ht,List.foldl_append] at mass
  have grows := bundled_mass_grows M ((qs.takeWhile pred).foldl (appendBundle M) s) tail
  have result := final_service_count M s (qs.takeWhile pred)
  change l≤((qs.takeWhile pred).foldl (appendBundle M) s).services ∧
    ((qs.takeWhile pred).foldl (appendBundle M) s).services<u ∧ u<K ∧
    ((qs.takeWhile pred).foldl (appendBundle M) s).history.length≤cap
  rw [result,init,Nat.zero_add]
  exact ⟨first,last,hu,by omega⟩

end GTAll.Service
