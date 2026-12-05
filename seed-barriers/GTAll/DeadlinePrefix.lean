import GTAll.FullDeadline

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def through (M : Model V C) (t : ℝ) : Model V C := {M with deadline:=some t}

theorem chosen_by_deadline (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (t : ℝ) {q : Bundle V C}
    (chosen : next (through M t) T blocked b s=some q) : q.source.time≤t := by
  cases win : winner (through M t) T b s with
  | none => simp [next,win] at chosen
  | some w =>
    simp [next,win] at chosen
    subst q
    unfold winner at win
    split at win
    · have ht := (Option.filter_eq_some.mp win).2
      simpa [through] using ht
    · contradiction

theorem full_history_by_deadline (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) (t : ℝ) (initial : ∀ e∈s.history,e.time≤t) :
    ∀ e∈((bundles (through M t) T blocked b f s).foldl (appendBundle M) s).history,e.time≤t := by
  induction f generalizing s with
  | zero => exact initial
  | succ f ih =>
    rw [bundles]
    split
    · exact initial
    · rename_i q chosen
      apply ih
      intro e he
      rcases List.mem_append.mp he with old | new
      · exact initial e old
      · exact (one_bundle_time M q e new).trans_le (chosen_by_deadline M T blocked b s t chosen)

/-- Moving the deadline later preserves the entire earlier ordered sequence,
    including all services tied at its old deadline. -/
theorem deadline_trace_prefix (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) {t t' : ℝ} (le : t≤t') :
    bundles (through M t) T blocked b f s <+: bundles (through M t') T blocked b f s := by
  have extend (s : State V C) {w : Slot V} (win : winner (through M t) T b s=some w) :
      winner (through M t') T b s=some w := by
    unfold winner at win ⊢
    split at win
    · rename_i allowed
      rw [if_pos (show s.history.length≤(through M t').massCap ∧ s.services<(through M t').serviceCap from allowed)]
      have h := Option.filter_eq_some.mp win
      apply Option.filter_eq_some.mpr
      exact ⟨h.1,by simpa [through] using (show (ofLex w).1≤t from by simpa [through] using h.2).trans le⟩
    · contradiction
  induction f generalizing s with
  | zero => exact List.prefix_rfl
  | succ f ih =>
    cases small : next (through M t) T blocked b s with
    | none => simp [bundles,small]
    | some q =>
      have large : next (through M t') T blocked b s=some q := by
        cases h : winner (through M t) T b s with
        | none => simp [next,h] at small
        | some w => simp only [next,h,Option.map_some,Option.some.injEq] at small
                    simpa only [next,extend s h,Option.map_some,Option.some.injEq] using small
      simp only [bundles,small,large,List.cons_prefix_cons,true_and]
      exact ih _

theorem deadline_history_prefix (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) {t t' : ℝ} (le : t≤t') :
    ((bundles (through M t) T blocked b f s).foldl (appendBundle M) s).history <+:
      ((bundles (through M t') T blocked b f s).foldl (appendBundle M) s).history := by
  obtain ⟨later,trace⟩ := deadline_trace_prefix M T blocked b f s le
  rw [←trace,List.foldl_append]
  exact history_grows M _ _

end GTAll.Service
