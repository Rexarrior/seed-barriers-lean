import GTAll.CountedSources

namespace GTAll.Service
open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

omit [Fintype V] in
private theorem both_room (M : Model V C) (s : State V C) (Q : List (Bundle V C))
    (c k : ℕ) (room : (Q.foldl (appendBundle M) s).history.length≤c ∧ (Q.foldl (appendBundle M) s).services<k) :
    s.history.length≤c ∧ s.services<k := by
  obtain ⟨hm,hk⟩ := room
  rw [final_service_count] at hk
  exact ⟨(history_grows M s Q).length_le.trans hm,by omega⟩

theorem cap_agreement (M : Model V C) (T : Finset V) (B : Finset C) (b : Edges V) (f : ℕ)
    (s : State V C) (cap K : ℕ) :
    let state := (bundles M T B b f s).foldl (appendBundle M) s
    state.history.length≤M.massCap → state.services<M.serviceCap →
    state.history.length≤cap → state.services<K →
    bundles (withCaps M cap K) T B b f s=bundles M T B b f s := by
  dsimp only
  induction f generalizing s with
  | zero => intros; rfl
  | succ f ih =>
    intro largeH largeS smallH smallS
    obtain ⟨om,os⟩ := both_room M s _ _ _ ⟨largeH,largeS⟩
    obtain ⟨cm,cs⟩ := both_room M s _ _ _ ⟨smallH,smallS⟩
    have eq : next (withCaps M cap K) T B b s=next M T B b s := by
      simp [next,winner,withCaps,om,os,cm,cs]
    simp only [bundles,eq]
    cases n : next M T B b s with
    | none => rfl
    | some q =>
      simp only [bundles,n,List.foldl_cons] at largeH largeS smallH smallS
      exact congrArg (List.cons q) (ih _ largeH largeS smallH smallS)

/-- Actual physical success of the full process implies equality of its
    entire ordered trace with the auxiliary trace, for arbitrary positive
    caps (also when the stated cap exceeds the total number of vertices). -/
theorem original_full_agreement (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (b : Edges V) (t : ℝ) (deadline : M.deadline=some t) (success : ¬crossesCaps M order b t) :
    let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
    let s := initial order ∅
    bundles M ∅ ∅ b M.serviceCap s=bundles A ∅ ∅ b (Fintype.card V+1) s := by
  let N := Fintype.card V
  let A := through (withCaps M N (N+1)) t
  let s := initial order (∅ : Finset C)
  let Q := bundles A ∅ ∅ b (N+1) s
  let last := Q.foldl (appendBundle A) s
  have geo : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have va := initial_valid A order ∅ unique fixed
  have stop := full_stopped A geo ∅ ∅ b s va (Nat.zero_le _) (le_refl N) (Nat.lt_succ_self _)
  change last.history.length≤N ∧ last.services<N+1 ∧ _ at stop
  have nd : (last.history.map Event.vertex).Nodup := (valid_prefix A geo ∅ ∅ b _ s va Q List.prefix_rfl).unique
  have hc : (labels last.history).card=last.history.length := by rw [labels,List.toFinset_card_of_nodup nd,List.length_map]
  have cnt := capped_source_count A geo order unique fixed b
  change (upperSources A order b).card=last.services ∧ M.slow∩labels last.history=upperSources A order b at cnt
  change ¬(M.massCap<(labels last.history).card ∨ M.serviceCap≤(M.slow∩labels last.history).card) at success
  rw [hc,cnt.2,cnt.1] at success
  push_neg at success
  have caps : withCaps A M.massCap M.serviceCap=M := by cases M; simp_all [A,through,withCaps]
  have old := fuel_after_service_cap A ∅ ∅ b (N+1) M.serviceCap s (by change N+1≤0+(N+1); omega)
  have small := fuel_after_service_cap M ∅ ∅ b M.serviceCap (N+1) s (by change M.serviceCap≤0+M.serviceCap; omega)
  have eq := cap_agreement A ∅ ∅ b ((N+1)+M.serviceCap) s M.massCap M.serviceCap
  simp only [old,caps] at eq
  change bundles M ∅ ∅ b M.serviceCap s=Q
  rw [←small,Nat.add_comm M.serviceCap]
  exact eq stop.1 stop.2.1 success.1 success.2

/-- On upper success, every lower nonordinary source is present above and
    the exact difference in ranks is the number paid in equation (ae-rank). -/
theorem actual_extra_rank (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (delay : ∀ u∈M.slow,0≤M.delay u) (positive : ∀ u∈M.slow,0<M.threshold u)
    (b : Edges V) (e : Sym2 V) (t : ℝ) (nn : 0≤t) (deadline : M.deadline=some t)
    (success : ¬crossesCaps M order (Function.update b e true) t) :
    let up := Function.update b e true
    let lo := Function.update b e false
    (M.slow∩labels (fullHistory M order up t)).card =
      (M.slow∩labels (fullHistory M order lo t)).card + (missingSources M order t e up).card := by
  let up := Function.update b e true
  let lo := Function.update b e false
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  have same := original_full_agreement M g order unique fixed up t deadline success
  have counts := (capped_source_count M g order unique fixed up).2
  rw [same] at counts
  change M.slow∩labels (fullHistory M order up t)=upperSources M order up at counts
  have monotone := full_edge_monotone M g order unique fixed complete delay positive lo up
    (fun i hi => by by_cases h : i=e <;> simp_all [up,lo,Function.update_of_ne]) t nn
  have sub : M.slow∩labels (fullHistory M order lo t) ⊆ M.slow∩labels (fullHistory M order up t) := inter_subset_inter_left monotone
  have miss : missingSources M order t e up =
      (M.slow∩labels (fullHistory M order up t)) \ (M.slow∩labels (fullHistory M order lo t)) := by
    ext v
    simp only [missingSources,←counts,mem_filter,ServedBy,mem_sdiff,mem_inter,up,lo,Function.update_idem]
    constructor
    · rintro ⟨⟨sv,high⟩,absent⟩; exact ⟨⟨sv,high⟩,fun h => absent h.2⟩
    · rintro ⟨⟨sv,high⟩,absent⟩; exact ⟨⟨sv,high⟩,fun h => absent ⟨sv,h⟩⟩
  change (M.slow∩labels (fullHistory M order up t)).card = (M.slow∩labels (fullHistory M order lo t)).card + (missingSources M order t e up).card
  rw [miss,card_sdiff sub]
  have := card_le_card sub
  omega

end GTAll.Service
