import GTAll.DeadlineRecoveredContacts

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def bundleObservation (q : Bundle V C) := (q.source.vertex,q.source.time,q.hits)

noncomputable def lastTraceState (M : Model V C) (b : Edges V) (f : ℕ) (s : State V C) :=
  (bundles M ∅ ∅ b f s).foldl (appendBundle M) s

/-- At fixed per-label delays, identical completed U and slow-nonseed J readings
determine every actual outside source, its timestamp and all first-contact roots.
The two graphs and all private fillers may differ. Both original caps are retained. -/
theorem reconstruct_original_trace (M : Model V C) (pos : ∀ v∈M.slow,0<M.threshold v)
    (b b' : Edges V) (f n : ℕ) (s t : State V C) (pre : sameServicePrefix s t)
    (pad pad' : ℕ → V → Bool) (post post' : ℕ → V → Bool)
    (j j' : V → Event V → Bool) (after after' : V → Fin n → Bool)
    (room : (lastTraceState M b f s).history.length≤n)
    (rows : ∀ i<f,∀ v c,M.component v=some c →
      completedUValue (physicalUColumns M b pad f s) post i v=
        completedUValue (physicalUColumns M b' pad' f t) post' i v)
    (marks : ∀ v∈M.slow,v∉M.seed →
      physicalJTape M b (lastTraceState M b f s).history j after v=
        physicalJTape M b' (lastTraceState M b' f t).history j' after' v) :
    (bundles M ∅ ∅ b f s).map bundleObservation=(bundles M ∅ ∅ b' f t).map bundleObservation ∧
      sameServicePrefix (lastTraceState M b f s) (lastTraceState M b' f t) := by
  induction f generalizing s t post post' with
  | zero => exact ⟨rfl,pre⟩
  | succ f ih =>
    have pref := history_grows M s (bundles M ∅ ∅ b (f+1) s)
    have pref' := history_grows M t (bundles M ∅ ∅ b' (f+1) t)
    have win := winner_from_physical_marks M b b' s t _ _ pref pref'
      (pref.length_le.trans room) pre.2.1 pre.1 pre.2.2.2 j j' after after' pos marks ∅
    cases chosen : winner M ∅ b s with
    | none =>
      have w' := win.symm.trans chosen
      have stop : next M ∅ ∅ b s=none := by simp [next,chosen]
      have stop' : next M ∅ ∅ b' t=none := by simp [next,w']
      simpa [lastTraceState,bundles,stop,stop'] using pre
    | some w =>
      have w' := win.symm.trans chosen
      let q := selectedBundle M ∅ b s (ofLex w).2 (ofLex w).1
      let q' := selectedBundle M ∅ b' t (ofLex w).2 (ofLex w).1
      have a : next M ∅ ∅ b s=some q := by simp [next,chosen,q,selectedBundle]
      have a' : next M ∅ ∅ b' t=some q' := by simp [next,w',q',selectedBundle]
      have hits : q.hits=q'.hits := by
        apply contacts_from_physical_column M b b' pad pad' s t q q' rfl pre.2.2.1 a a'
        intro v c member
        simpa [completedUValue,physicalUColumns,a,a'] using rows 0 (Nat.zero_lt_succ _) v c member
      have sync := append_same_service_prefix M s t q q' pre rfl rfl hits
      let s' := appendBundle M s q
      let t' := appendBundle M t q'
      have left : lastTraceState M b (f+1) s=lastTraceState M b f s' := by simp [lastTraceState,bundles,a,s']
      have right : lastTraceState M b' (f+1) t=lastTraceState M b' f t' := by simp [lastTraceState,bundles,a',t']
      rw [left] at room
      simp only [left,right] at marks
      have nextRows (i : ℕ) (hi : i<f) (v : V) (c : C) (member : M.component v=some c) :
          completedUValue (physicalUColumns M b pad f s') (fun k => post (k+1)) i v=
            completedUValue (physicalUColumns M b' pad' f t') (fun k => post' (k+1)) i v := by
        simpa [completedUValue,physicalUColumns,a,a',s',t'] using rows (i+1) (by omega) v c member
      obtain ⟨steps,final⟩ := ih s' t' sync (fun k => post (k+1)) (fun k => post' (k+1)) room nextRows marks
      have obs : bundleObservation q=bundleObservation q' := by
        change (_,_,q.hits)=(_,_,q'.hits)
        rw [hits]; rfl
      exact ⟨by simpa only [bundles,a,a',List.map_cons,obs,List.cons.injEq,true_and] using steps,
        left.symm ▸ right.symm ▸ final⟩

end GTAll.Service
