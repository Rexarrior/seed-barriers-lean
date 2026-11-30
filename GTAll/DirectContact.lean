import GTAll.MixedEdgePrefix
import GTAll.ContactClosure

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
/-- If the lower scan from a common source never entered this component, the
    upper scan with a single original edge forced on has exactly its forced
    endpoint as the selected first root, in the actual fixed scan order. -/
theorem forced_contact_is_root (M : Model V C) (u w : V) (c : C) (blocked seen : Finset C)
    (b : Edges V) (scanned : w∈M.scan) (ordinary : M.component w=some c)
    (allowed : c∉blocked) (fresh : c∉seen)
    (nohit : ∀ z,(c,z)∉contacts M.component u (Function.update b s(u,w) false) blocked M.scan seen) :
    (c,w)∈contacts M.component u (Function.update b s(u,w) true) blocked M.scan seen := by
  let up := Function.update b s(u,w) true
  let lo := Function.update b s(u,w) false
  obtain ⟨z,hit⟩ := contact_scan_covers M.component u up blocked M.scan seen w c scanned ordinary
    (by simp [up]) allowed fresh
  by_cases eq : z=w
  · simpa [eq] using hit
  have edge := entering_contact _ _ _ _ _ _ hit
  have ne : s(u,z)≠s(u,w) := fun h => eq ((GTAll.Energy.edgeAt u).injective h)
  have present : lo s(u,z)=true := by simpa [lo,up,Function.update_of_ne ne] using edge.2.1
  have inScan (query : List V) (visited : Finset C)
      (found : (c,z)∈contacts M.component u up blocked query visited) : z∈query := by
    induction query generalizing visited with
    | nil => simp [contacts] at found
    | cons a query ih =>
      cases ca : M.component a with
      | none => exact List.mem_cons_of_mem _ (ih _ (by simpa [contacts,ca] using found))
      | some d =>
        simp only [contacts,ca] at found
        split at found
        · rcases List.mem_cons.mp found with eq | later
          · exact List.mem_cons.mpr (Or.inl (Prod.mk.inj eq).2)
          · exact List.mem_cons_of_mem _ (ih _ later)
        · exact List.mem_cons_of_mem _ (ih _ found)
  obtain ⟨v,yes⟩ := contact_scan_covers M.component u lo blocked M.scan seen z c (inScan _ _ hit) edge.1 present allowed fresh
  exact False.elim (nohit v yes)

/-- The capped upper history reaches the source in the same slot as the
    lower history and includes the entire new direct-root bundle, also
    when entering this component first crosses the mass cap. -/
theorem direct_root_bundle (M : Model V C) (g : Geometry M) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (s : State V C) (f : ℕ) (u w : V) (c : C)
    (P : List (Bundle V C)) (q : Bundle V C)
    (low : (P++[q]) <+: bundles M T blocked (Function.update b s(u,w) false) f s)
    (source : q.source.vertex=u) (scanned : w∈M.scan) (ordinary : M.component w=some c)
    (allowed : c∉blocked) (fresh : c∉(P.foldl (appendBundle M) s).seen)
    (freshW : w∉labels (P.foldl (appendBundle M) s).history)
    (miss : ∀ v,(c,v)∉q.hits) :
    ∃ q' : Bundle V C,(P++[q']) <+: bundles M T blocked (Function.update b s(u,w) true) f s ∧
      q'.source.vertex=u ∧ q'.source.time=q.source.time ∧ (c,w)∈q'.hits := by
  let e := s(u,w)
  let past := P.foldl (appendBundle M) s
  obtain ⟨nextLow,room⟩ := prefix_next M T blocked _ f s P low
  have prop := scheduled_properties M T blocked _ past nextLow
  have freshU : u∉labels past.history := fun hu => prop.2.2.1 (source ▸ List.mem_toFinset.mp hu)
  obtain ⟨pre,win⟩ := untouched_prefix_then_winner M g T blocked b s f u w P ((List.prefix_append _ _).trans low) freshU freshW
  change next M T blocked (Function.update b e false) past=some q at nextLow
  change winner M T (Function.update b e true) past=winner M T (Function.update b e false) past at win
  cases l : winner M T (Function.update b e false) past with
  | none => simp [next,l] at nextLow
  | some slot =>
    have hitLow := prop.2.2.2.2.2.2.1
    let lower : Bundle V C := ⟨⟨(ofLex slot).2,(ofLex slot).1,score M.seed M.threshold (Function.update b e false) past.history (ofLex slot).2⟩,
      contacts M.component (ofLex slot).2 (Function.update b e false) blocked M.scan past.seen⟩
    have exactq : lower=q := by
      unfold next at nextLow
      rw [l] at nextLow
      exact Option.some.inj nextLow
    have label : (ofLex slot).2=u := (congrArg (fun z : Bundle V C => z.source.vertex) exactq).trans source
    have sameTime : (ofLex slot).1=q.source.time := congrArg (fun z : Bundle V C => z.source.time) exactq
    let q' : Bundle V C := ⟨⟨u,(ofLex slot).1,score M.seed M.threshold (Function.update b e true) past.history u⟩,
      contacts M.component u (Function.update b e true) blocked M.scan past.seen⟩
    have take : next M T blocked (Function.update b e true) past=some q' := by
      unfold next
      rw [win,l]
      cases label
      rfl
    refine ⟨q',prefix_next_extend M T blocked _ f s P pre room take,rfl,sameTime,?_⟩
    apply forced_contact_is_root M u w c blocked past.seen b scanned ordinary allowed fresh
    intro v
    simpa only [hitLow,source] using miss v

end GTAll.Service
