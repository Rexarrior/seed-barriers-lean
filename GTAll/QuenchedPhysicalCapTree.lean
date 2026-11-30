import GTAll.QuenchedPhysicalQueryStep
import GTAll.ServiceCapReplay
import GTAll.QuenchedTreeComposition

namespace GTAll.Service
open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
open scoped Classical

/-- Decide whether an outside service is due using only rows of earlier
senders. This handles exact equality at a cap without reading the next row. -/
noncomputable def dueQuery (M : Model V C) (T : Finset V) (s : State V C) :
    Tree ↥(randomEdges M.slow) Bool :=
  readBlock (fun _ => false) (fun b => .stop ((winner M T (liftFree (randomEdges M.slow) b) s).isSome))
    (rowAddresses M.slow (labels s.history)).toList

omit [DecidableEq C] in
theorem due_query_exact (M : Model V C) (T : Finset V) (s : State V C) (b : Bits ↥(randomEdges M.slow)) :
    (dueQuery M T s).run b=(rowAddresses M.slow (labels s.history),
      (winner M T (liftFree (randomEdges M.slow) b) s).isSome) := by
  simp only [dueQuery,read_block_run,Finset.toList_toFinset,Tree.run,union_empty]
  apply congrArg (fun w : Option (Slot V) => (rowAddresses M.slow (labels s.history),w.isSome))
  apply winner_from_served_rows
  intro e he u
  have cover : e.vertex∈labels s.history := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
  by_cases free : s(u,e.vertex)∈randomEdges M.slow
  · have addr : (⟨s(u,e.vertex),free⟩ : ↥(randomEdges M.slow))∈rowAddresses M.slow (labels s.history) :=
      mem_filter.mpr ⟨mem_univ _,e.vertex,cover,Sym2.mem_mk_right _ _⟩
    simp only [liftFree,dif_pos free,splice,if_pos addr]
  · simp only [liftFree,dif_neg free]

/-- None is abort. When a component would overflow, its outgoing rows
are never examined. The outside service which exposed that component
has already been admitted. Private initial histories need no queries. -/
noncomputable def cappedHistoryTree (M : Model V C) (T : Finset V) (blocked : Finset C)
    (cap K : ℕ) : ℕ → State V C → Tree ↥(randomEdges M.slow) (Option (State V C))
  | f,s =>
    if cap<s.history.length ∨ K<s.services then .stop none else
    match f with
    | 0 => .stop (some s)
    | f+1 =>
      if s.history.length=cap ∨ s.services=K then
        (dueQuery M T s).continueWith (fun due => .stop (if due then none else some s))
      else
        (physicalQueryStep M T blocked s).continueWith (fun q =>
          match q with
          | none => .stop (some s)
          | some a => cappedHistoryTree M T blocked cap K f (appendBundle M s a))

/-- Normal output on every outcome whose actual full trajectory obeys the
two individual limits. All event times and identities are preserved. -/
theorem capped_tree_on_actual_success (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Bits ↥(randomEdges M.slow)) (cap K f : ℕ) (s : State V C) :
    let x := liftFree (randomEdges M.slow) b
    let final := (bundles M T blocked x f s).foldl (appendBundle M) s
    final.history.length≤cap → final.services≤K →
    ((cappedHistoryTree M T blocked cap K f s).run b).2=some final := by
  induction f generalizing s with
  | zero =>
    intro x final hm hs
    change s.history.length≤cap at hm
    change s.services≤K at hs
    simp only [cappedHistoryTree,not_lt.mpr hm,not_lt.mpr hs,or_self,if_false,Tree.run]
    rfl
  | succ f ih =>
    intro x final hm hs
    have ml := ((history_grows M s (bundles M T blocked x (f+1) s)).length_le).trans hm
    have sc : s.services≤K := by
      change ((bundles M T blocked x (f+1) s).foldl (appendBundle M) s).services≤K at hs
      rw [final_service_count] at hs
      omega
    rw [cappedHistoryTree,if_neg (not_or.mpr ⟨not_lt.mpr ml,not_lt.mpr sc⟩)]
    cases h : next M T blocked x s with
    | none =>
      have stop : winner M T x s=none := by
        cases hw : winner M T x s with
        | none => rfl
        | some w => rw [next,hw] at h; contradiction
      have hactual : next M T blocked (liftFree (randomEdges M.slow) b) s=none := h
      have endState : final=s := by simp only [final,bundles,h,List.foldl_nil]
      by_cases atCap : s.history.length=cap ∨ s.services=K
      · simp only [if_pos atCap,continue_run,due_query_exact,show winner M T (liftFree (randomEdges M.slow) b) s=none from stop,Option.isSome_none, Bool.false_eq_true,if_false,Tree.run,endState]
      · simp only [if_neg atCap,continue_run,(original_query_step_value M T blocked s b).1,hactual,Tree.run,endState]
    | some a =>
      let s' := appendBundle M s a
      have m' : ((bundles M T blocked x f s').foldl (appendBundle M) s').history.length≤cap := by
        simpa only [final,bundles,h,List.foldl_cons] using hm
      have k' : ((bundles M T blocked x f s').foldl (appendBundle M) s').services≤K := by
        simpa only [final,bundles,h,List.foldl_cons] using hs
      have room := ((history_grows M s' (bundles M T blocked x f s')).length_le).trans m'
      change (s.history ++ a.source :: expand M.walk a.source.time a.source.score a.hits).length≤cap at room
      simp only [List.length_append,List.length_cons] at room
      have paid := k'
      rw [final_service_count] at paid
      change s.services+1+_≤K at paid
      have inside : ¬(s.history.length=cap ∨ s.services=K) := by omega
      have hactual : next M T blocked (liftFree (randomEdges M.slow) b) s=some a := h
      simp only [if_neg inside,continue_run,(original_query_step_value M T blocked s b).1,hactual]
      simpa only [final,bundles,h,List.foldl_cons] using ih s' m' k'
end GTAll.Service
