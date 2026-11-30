import GTAll.CompensatedTrace

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype C] in
private theorem response_ext (M : Model V C) (s : State V C) (e : Sym2 V) (p : ℝ)
    (r v : PrefixRecord V C) (lo : r.lower=v.lower) (hi : r.upper=v.upper) (c : C) :
    componentResponse M s e p r c=componentResponse M s e p v c := by
  simp only [componentResponse,lowState,upState,extraRank,lo,hi]

set_option maxHeartbeats 90000 in
/-- Deterministic increment at every fixed upper slot, including intervening
    common slots and stops. An overshoot at this slot cannot suppress it. -/
theorem true_row_difference (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (e : Sym2 V) (k : ℕ) (room : k<M.serviceCap)
    (t : ℝ) (deadline : M.deadline=some t) {p : ℝ} (h1 : p<1) (x : Edges V) :
    let s := initial order ∅
    let r := physicalRecord M s e k t x
    let v := physicalRecord M s e (k+1) t x
    compensated M s e p v - compensated M s e p r = changedRow M s e r p x := by
  let s := initial order (∅:Finset C)
  let r := physicalRecord M s e k t x
  let v := physicalRecord M s e (k+1) t x
  let U := labels (lowState M s r).history
  let a := upState M s r
  let y := Function.update x e true
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  have lo : v.lower=r.lower := rfl
  have usedEq : labels (lowState M s r).history=U := rfl
  have lower : lowState M s v=lowState M s r := rfl
  have step : v.upper=r.upper++(next M ∅ ∅ y a).toList := next_fixed_index M s y k
  have actualSlot : winner M ∅ y a=rowSlot M s e r := upper_slot_predictable A M s e _ k x
  change (∑ c,componentResponse M s e p v c) - ∑ c,componentResponse M s e p r c =
    ∑ c∈liveComponents M s e r,physicalWeight M s r p c*hitInnovation p (physicalBlock M s e r c) x
  rw [←sum_sub_distrib,←sum_filter_add_sum_filter_not univ (fun c => c∈liveComponents M s e r)]
  have outside (c : C) (hc : c∉liveComponents M s e r) : componentResponse M s e p v c-componentResponse M s e p r c=0 := by
    by_cases switch : switched M U=true
    · by_cases allow : c∉(lowState M s r).seen ∧ ¬recordRoot M e U c
      · cases win : rowSlot M s e r with
        | none =>
          have stop : next M ∅ ∅ y a=none := by simp [next,actualSlot,win]
          have up : v.upper=r.upper := by simpa [stop] using step
          rw [response_ext M s e p v r lo up,sub_self]
        | some w =>
          let q : Bundle V C := ⟨⟨(ofLex w).2,(ofLex w).1,score M.seed M.threshold y a.history (ofLex w).2⟩,
            contacts M.component (ofLex w).2 y ∅ M.scan a.seen⟩
          have take : next M ∅ ∅ y a=some q := by simp [next,actualSlot,win,q]
          have append : v.upper=r.upper++[q] := by simpa [take] using step
          have state : upState M s v=appendBundle M a q := by simp [upState,a,append,List.foldl_append]
          by_cases common : q.source.vertex∈U
          · have rank : extraRank M s v=extraRank M s r := by simpa only [usedEq,if_pos common,Nat.add_zero] using rank_append M s r v q lo append
            have same : c∈(upState M s v).seen ↔ c∈a.seen := by
              rw [state,seen_after_service M a y scan take]
              apply or_iff_left
              rintro ⟨z,hz,on⟩
              have no := common_nonroot_no_contact M g order unique fixed complete scan e k t x _ (scheduled_properties M ∅ ∅ y a take).1
                common c (fun bad => allow.2 ((record_root_exact M order e k t x c).mpr bad)) allow.1 z hz
              exact Bool.noConfusion (on.symm.trans no)
            simp only [componentResponse,lower,rank,same,a,sub_self]
          · have selected : extraSlot M s e r=some q.source.vertex := by
              change (if switched M U then ((rowSlot M s e r).map (fun w => (ofLex w).2)).filter (fun u => decide (u∉U)) else none)=some q.source.vertex
              simp [switch,win,q,show (ofLex w).2∉U from common]
            have prev : c∈a.seen := by
              apply Classical.byContradiction; intro absent
              apply hc
              unfold liveComponents; rw [selected]; simpa only [Option.isSome_some,if_true,mem_filter,mem_univ,true_and] using And.intro allow.1 (And.intro absent allow.2)
            have after : c∈(upState M s v).seen := state ▸ mem_union_left _ prev
            simp [componentResponse,lower,prev,after,entry_one h1,a]
      · have stop : ¬(switched M U=true ∧ c∉(lowState M s r).seen ∧ ¬recordRoot M e U c) := fun yes => allow yes.2
        simp only [componentResponse,lower,usedEq,if_neg stop,sub_self]
    · have stop : ¬(switched M U=true ∧ c∉(lowState M s r).seen ∧ ¬recordRoot M e U c) := fun yes => switch yes.1
      simp only [componentResponse,lower,usedEq,if_neg stop,sub_self]
  have inside (c : C) (hc : c∈liveComponents M s e r) :
      componentResponse M s e p v c-componentResponse M s e p r c =
        physicalWeight M s r p c*hitInnovation p (physicalBlock M s e r c) x := by
    cases slot : extraSlot M s e r with
    | none => simp [liveComponents,slot] at hc
    | some u =>
      obtain ⟨switch,miss,w,win,vertex⟩ := slot_details M s e r slot
      have info : c∉(lowState M s r).seen ∧ c∉a.seen ∧ ¬recordRoot M e U c := by simpa [liveComponents,slot,a,U] using hc
      let q : Bundle V C := ⟨⟨u,(ofLex w).1,score M.seed M.threshold y a.history u⟩,contacts M.component u y ∅ M.scan a.seen⟩
      have take : next M ∅ ∅ y a=some q := by simp [next,actualSlot,win,q,vertex]
      have append : v.upper=r.upper++[q] := by simpa [take] using step
      have state : upState M s v=appendBundle M a q := by simp [upState,a,append,List.foldl_append]
      have rank : extraRank M s v=extraRank M s r+1 := by
        have absent : q.source.vertex∉U := miss
        simpa only [usedEq,if_neg absent] using rank_append M s r v q lo append
      have forced := live_block_excludes_forced M g order unique fixed e k room t deadline x c hc
      change e∉physicalBlock M s e r c at forced
      have no : e∉(members M c).map (edgeAt q.source.vertex) := by simpa only [physicalBlock,slot] using forced
      have yes := new_component_indicator M a x e scan c take info.2.1 no
      have delta :=  one_physical_increment h1 ((members M c).map (edgeAt u)) x (M.slow∩U).card (extraRank M s r)
        (members M c).card (card_map _) _ yes
      have enabled : switched M U=true ∧ c∉(lowState M s r).seen ∧ ¬recordRoot M e U c := ⟨switch,info.1,info.2.2⟩
      have upEq : upState M s r=a := rfl
      simp only [componentResponse,lower,usedEq,if_pos enabled,state,rank,upEq,if_neg info.2.1,
        physicalWeight,physicalBlock,slot]
      exact delta
  have liveFilter : univ.filter (fun c => c∈liveComponents M s e r)=liveComponents M s e r := by ext c; simp
  rw [liveFilter,sum_eq_zero (fun c hc => outside c (mem_filter.mp hc).2),add_zero]
  exact sum_congr rfl inside

end GTAll.Service
