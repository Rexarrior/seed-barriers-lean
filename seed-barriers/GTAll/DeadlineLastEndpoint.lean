import GTAll.DeadlinePhysicalPrefix
import GTAll.ServiceChronology
import GTAll.MixedEdgePrefix

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private theorem all_after_clock (M : Model V C) (b : Edges V) (f : ℕ) (s : State V C)
    (delay : ∀ u∈M.slow,0≤M.delay u) (t : ℝ)
    (lowerBound : ∀ w∈calendar M.slow M.seed ∅ M.threshold M.delay b s.history,t≤(ofLex w).1) :
    ∀ q∈bundles M ∅ ∅ b f s,t≤q.source.time := by
  induction f generalizing s t with
  | zero => simp [bundles]
  | succ k ih =>
    cases step : next M ∅ ∅ b s with
    | none => simp [bundles,step]
    | some a =>
      have first := lowerBound _ (scheduled_le_all M ∅ ∅ b s step).1
      intro q h
      rcases List.mem_cons.mp (by simpa only [bundles,step] using h) with eq|later
      · exact eq ▸ first
      · exact first.trans (ih (appendBundle M s a) a.source.time
          (next_calendar_after_service M ∅ ∅ b s delay step) q later)

private theorem ordered_sources (M : Model V C) (b : Edges V) (f : ℕ) (s : State V C)
    (delay : ∀ u∈M.slow,0≤M.delay u) :
    (bundles M ∅ ∅ b f s).Pairwise (fun q z => q.source.time≤z.source.time) := by
  induction f generalizing s with
  | zero => simp [bundles]
  | succ k ih =>
    cases step : next M ∅ ∅ b s with
    | none => simp [bundles,step]
    | some a =>
      simp only [bundles,step,List.pairwise_cons]
      exact ⟨all_after_clock M b k _ delay a.source.time (next_calendar_after_service M ∅ ∅ b s delay step),ih _⟩

private theorem below_last (l : List ℝ) (ord : l.Pairwise (·≤·)) (t x : ℝ) (hx : x∈l) :
    x≤l.getLastD t := by
  induction l generalizing t x with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.getLastD_cons]
    rcases List.mem_cons.mp hx with rfl|later
    · cases ys with
      | nil => exact le_rfl
      | cons a b => exact (List.pairwise_cons.mp ord).1 _ (by rw [List.getLastD_cons]; exact List.getLastD_mem_cons)
    · exact ih (List.pairwise_cons.mp ord).2 y x later

/-- Both inclusive and strict physical deadline counts follow from the
two last-service timestamps, for each original nonnegative duration
vector. The upper rank must be reached and nonzero, and its total mass
is that of the complete bundle. A zero lower rank is allowed. -/
theorem physical_deadline_last_times (M : Model V C) (nod : M.deadline=none) (b : Edges V)
    (delay : ∀ u∈M.slow,0≤M.delay u) (f : ℕ) (s : State V C) (zero : s.services=0)
    (τ : ℝ) (l u K cap : ℕ) (lu : l≤u) (positive : 0<u) (uK : u<K) :
    let qs := bundles M ∅ ∅ b f s
    let ts (k : ℕ) := ((qs.take k).map (fun q => q.source.time)).getLastD 0
    u≤qs.length → ts l≤τ → τ<ts u → ((qs.take u).foldl (appendBundle M) s).history.length≤cap →
    let endState := (bundles (through M τ) ∅ ∅ b f s).foldl (appendBundle M) s
    l≤endState.services ∧ endState.services<u ∧ u<K ∧ endState.history.length≤cap := by
  let qs := bundles M ∅ ∅ b f s
  dsimp only
  intro reached lower higher mass
  apply physical_deadline_counts M nod ∅ ∅ b f s τ l u K cap zero uK (lu.trans reached) _ _ mass
  · intro q h
    have sorted := (ordered_sources M b f s delay).sublist (List.take_sublist l qs)
    have sortedTimes : ((qs.take l).map (fun a => a.source.time)).Pairwise (·≤·) := List.pairwise_map.mpr sorted
    exact (below_last _ sortedTimes 0 q.source.time (List.mem_map.mpr ⟨q,h,rfl⟩)).trans lower
  · let L := (qs.take u).map (fun a => a.source.time)
    change u≤qs.length at reached
    have len : L.length=u := by simp [L,List.length_take,min_eq_left reached]
    have nonempty : L≠[] := fun eq => by rw [eq] at len; simp at len; omega
    have mem : L.getLastD 0∈L := by cases eq : L with
                                     | nil => contradiction
                                     | cons a t => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
    obtain ⟨q,hq,id⟩ := List.mem_map.mp mem
    exact ⟨q,hq,id.symm ▸ higher⟩

end GTAll.Service
