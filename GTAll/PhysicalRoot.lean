import GTAll.SuccessfulCounts
import GTAll.DirectContact

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- The root selection tests a physical mixed edge against the complete
    lower history alone: its slow endpoint has served and its ordinary
    endpoint is still outside the lower history. -/
def DirectRoot (M : Model V C) (order : List (C × V)) (b : Edges V) (e : Sym2 V) (t : ℝ) (c : C) : Prop :=
  ∃ u w,u∈M.slow ∧ ServedBy M order (Function.update b e false) t u ∧
    M.component w=some c ∧ ¬ServedBy M order (Function.update b e false) t w ∧ e=s(u,w)

theorem direct_root_unique (M : Model V C) (g : Geometry M) (order : List (C × V))
    (b : Edges V) (e : Sym2 V) (t : ℝ) {c d : C}
    (hc : DirectRoot M order b e t c) (hd : DirectRoot M order b e t d) : c=d := by
  obtain ⟨u,w,slow,_,comp,_,eq⟩ := hc
  obtain ⟨v,z,sv,_,cz,_,eq'⟩ := hd
  rcases Sym2.eq_iff.mp (eq.symm.trans eq') with ⟨_,rfl⟩ | ⟨rfl,_⟩
  · exact Option.some.inj (comp.symm.trans cz)
  · rw [g.slow _ slow] at cz
    contradiction

omit [Fintype V] in
private theorem seen_grows (M : Model V C) (s : State V C) (qs : List (Bundle V C)) :
    s.seen ⊆ (qs.foldl (appendBundle M) s).seen := by
  induction qs generalizing s with
  | nil => exact Subset.rfl
  | cons q qs ih =>
    intro c hc
    exact ih _ (mem_union_left _ hc)

/-- Every switched-on direct root charges its very own first-entry edge in
    the capped forced-upper process on the original, unfixed edge indicators. -/
theorem direct_root_actual (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (e : Sym2 V) (t : ℝ) (deadline : M.deadline=some t)
    (success : ¬crossesCaps M order (Function.update b e false) t) {c : C} (root : DirectRoot M order b e t c) :
    ∃ q∈bundles M ∅ ∅ (Function.update b e true) M.serviceCap (initial order ∅),
      ∃ w,(c,w)∈q.hits ∧ e=s(q.source.vertex,w) := by
  obtain ⟨u,w,slow,served,comp,absent,rfl⟩ := root
  let e := s(u,w)
  let lo := Function.update b e false
  let s := initial order (∅ : Finset C)
  let Q := bundles M ∅ ∅ lo M.serviceCap s
  let final := Q.foldl (appendBundle M) s
  have eq := original_full_agreement M g order unique fixed lo t deadline success
  have sameH : final.history=fullHistory M order lo t := by
    change ((bundles M ∅ ∅ lo M.serviceCap s).foldl (appendBundle M) s).history=_
    rw [eq]; rfl
  have cc := final_closed M g ∅ lo M.serviceCap s (initial_closed M order lo fixed complete g)
  change w∉labels (fullHistory M order lo t) at absent
  change u∈labels (fullHistory M order lo t) at served
  have noSeen : c∉final.seen := fun seen => absent (sameH ▸ cc.1 c seen w comp)
  have count := (capped_source_count M g order unique fixed lo).2
  change M.slow∩labels final.history=upperSources M order lo at count
  have source : u∈upperSources M order lo := count ▸ mem_inter.mpr ⟨slow,sameH.symm ▸ served⟩
  obtain ⟨q,hq,hu⟩ : ∃ q∈Q,q.source.vertex=u := by simpa [upperSources,Q,s,labels] using source
  obtain ⟨P,tail,split⟩ := List.append_of_mem hq
  have pref : (P++[q]) <+: Q := ⟨tail,by simp [split]⟩
  have sel := (prefix_next M ∅ ∅ lo M.serviceCap s P pref).1
  have prev : P <+: Q := (List.prefix_append _ _).trans pref
  obtain ⟨after,decomp⟩ := prev
  have pastSeen : (P.foldl (appendBundle M) s).seen ⊆ final.seen := by
    unfold final; rw [←decomp,List.foldl_append]; exact seen_grows _ _ _
  have pastHistory : (P.foldl (appendBundle M) s).history <+: final.history := by
    unfold final; rw [←decomp,List.foldl_append]; exact history_grows _ _ _
  have fresh : w∉labels (P.foldl (appendBundle M) s).history := by
    intro mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    apply absent
    rw [←sameH]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,pastHistory.sublist.subset ha,eq⟩)
  have miss (z : V) : (c,z)∉q.hits := fun hit => noSeen (preceding_hit M s hq hit)
  obtain ⟨q',upper,vertex,_,hit⟩ := direct_root_bundle M g ∅ ∅ b s M.serviceCap u w c P q pref hu
    (scan w) comp (by simp) (fun h => noSeen (pastSeen h)) fresh miss
  exact ⟨q',upper.sublist.subset (List.mem_append_right _ List.mem_cons_self),w,hit,by rw [vertex]⟩

end GTAll.Service
