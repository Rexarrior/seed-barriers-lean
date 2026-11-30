import GTAll.ServiceSlowTarget

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical

/-- A nonseed outside vertex that actually serves has two distinct
incident open edges from the capped exterior after its deletion.
The candidate set is defined on the graph with every incident bit
erased before any search, on the original numerical delay vector. -/
theorem served_nonseed_two_exterior_parents {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
    (M : Model V C) (g : Geometry M) (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ t∈order,M.component t.2=some t.1) (T : Deletion V C) (x : Edges V) (u : V)
    (slow : u∈M.slow) (ns : u∉M.seed) (two : 2≤M.threshold u) :
    u∈sources M order T x →
    let P := labels (candidates M order (delSlow T u) (exterior (incident {u}) x))
    ∃ s⊆P,s.card=2 ∧ ∀ v∈s,x s(u,v)=true := by
  classical
  intro served P
  let b := exterior (incident (removed M T)) x
  let s := initial order T.2
  let qs := simulation M order T x
  obtain ⟨e,he,id⟩ := List.mem_map.mp (List.mem_toFinset.mp served)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  have mem : q.source∈finalHistory M order T x := preceding_source M s hq
  have scoreId := scoreAt_exact (finalHistory M order T x) (final_valid M g order uniq fixed T x) q.source mem
  obtain ⟨pre,reached⟩ := source_reached M (removed M T) T.2 b s M.serviceCap hq
  have digit := (scheduled_properties M (removed M T) T.2 b _ (prefix_next M _ _ _ _ _ pre reached).1).2.2.2.2.2.1
  rw [id,score,if_neg ns] at digit
  have spos : 0<(scoreAt (finalHistory M order T x) u:ℝ) := by
    rw [←id,scoreId]
    exact_mod_cast (show 0<q.source.score by omega)
  let j := M.threshold u-1
  have sr : M.threshold u=j+1 := by dsimp only [j]; omega
  have maj := slow_target_score M g order uniq fixed T x u slow j sr
  let a : V → ℝ := fun v => (scoreAt (candidates M order (delSlow T u) (exterior (incident {u}) x)) v:ℝ)
  have pos : 0<parentMajorant (edgeAt u) P j a x := spos.trans_le maj
  have existsSet : ∃ t∈P.powersetCard (j+1),∀ v∈t,x s(u,v)=true := by
    by_contra no
    have zero : parentMajorant (edgeAt u) P j a x=0 := by
      apply sum_eq_zero
      intro t ht
      have absent : ¬∀ i∈t.map (edgeAt u),x i=true := fun all => no ⟨t,ht,fun v hv => all _ (mem_map.mpr ⟨v,hv,rfl⟩)⟩
      simp only [allPresent,if_neg absent,mul_zero]
    linarith only [zero,pos]
  obtain ⟨t,ht,on⟩ := existsSet
  obtain ⟨inside,card⟩ := mem_powersetCard.mp ht
  obtain ⟨out,sub,len⟩ := exists_subset_card_eq (s:=t) (show 2≤t.card by omega)
  exact ⟨out,sub.trans inside,len,fun v hv => on v (sub hv)⟩
end GTAll.Service
