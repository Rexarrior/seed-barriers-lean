import GTAll.ReplayRows

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype C] in
private theorem absent_ordinary (M : Model V C) (s : State V C) (valid : Valid M s) (c : C)
    (fresh : c∉s.seen) : Disjoint (members M c) (labels s.history) := by
  apply Finset.disjoint_left.mpr
  intro v cv used
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
  exact fresh (valid.seen a ha c (mem_filter.mp cv).2)

omit [Fintype C] in
theorem slot_details (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C) {u : V}
    (take : extraSlot M s e r=some u) :
    switched M (labels (lowState M s r).history)=true ∧ u∉labels (lowState M s r).history ∧
      ∃ w,rowSlot M s e r=some w ∧ (ofLex w).2=u := by
  unfold extraSlot at take
  dsimp only at take
  split at take
  · rename_i switch
    obtain ⟨tag,ne⟩ := Option.filter_eq_some.mp take
    obtain ⟨w,hw,eq⟩ := Option.map_eq_some'.mp tag
    exact ⟨switch,of_decide_eq_true ne,w,hw,eq⟩
  · contradiction

theorem live_block_free (M : Model V C) (g : Geometry M) (order : List (C × V)) (e : Sym2 V)
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (k : ℕ) (t : ℝ) (x : Edges V) (c : C) :
    let s := initial order ∅
    let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
    let r := physicalRecord M s e k t x
    c∈liveComponents M s e r → Disjoint (seenPairs A M s e r.lower r.upper) (physicalBlock M s e r c) := by
  let s := initial order (∅ : Finset C)
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  let r := physicalRecord M s e k t x
  change c∈liveComponents M s e r → _
  intro live
  cases h : extraSlot M s e r with
  | none => simp [liveComponents,h] at live
  | some u =>
    have info := slot_details M s e r h
    obtain ⟨w,hw,id⟩ := info.2.2
    have win := upper_slot_predictable A M s e (Fintype.card V+1) k x
    change winner M ∅ (Function.update x e true) (upState M s r)=rowSlot M s e r at win
    have choose := win.trans hw
    have scheduled : ∃ q,next M ∅ ∅ (Function.update x e true) (upState M s r)=some q ∧ q.source.vertex=u := by
      simp [next,choose,id]
    obtain ⟨q,chosen,label⟩ := scheduled
    have fresh := (scheduled_properties M ∅ ∅ _ _ chosen).2.2.1
    have valid := initial_valid M order ∅ unique fixed
    have gu := valid_prefix M g ∅ ∅ (Function.update x e true) k s valid r.upper List.prefix_rfl
    have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
    have gl := valid_prefix A ga ∅ ∅ (Function.update x e false) (Fintype.card V+1) s
      (initial_valid A order ∅ unique fixed) r.lower List.prefix_rfl
    have status : c ∉ (lowState M s r).seen ∧ c∉(upState M s r).seen ∧ ¬recordRoot M e (labels (lowState M s r).history) c := by simpa [liveComponents,h] using live
    rw [physicalBlock,h]
    exact free_in_both_records A M ⟨rfl,rfl⟩ s _ _ e u c info.2.1
      (fun used => fresh (label ▸ List.mem_toFinset.mp used))
      (absent_ordinary A _ gl c status.1) (absent_ordinary M _ gu c status.2.1)

theorem row_weight_size_bound (M : Model V C) (order : List (C × V)) (e : Sym2 V) (k : ℕ)
    (room : k<M.serviceCap) (t : ℝ) (x : Edges V) (c : C) {p A : ℝ} (hp : 0≤p) (h1 : p<1)
    (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹≤A) :
    let s := initial order ∅
    let r := physicalRecord M s e k t x
    c∈liveComponents M s e r → |physicalWeight M s r p c|≤A*(physicalBlock M s e r c).card := by
  let s := initial order (∅ : Finset C)
  let r := physicalRecord M s e k t x
  change c∈liveComponents M s e r → _
  intro hc
  rw [live_block_card M s e r hc]
  cases slot : extraSlot M s e r with
  | none => simp [liveComponents,slot] at hc
  | some u =>
    have switch := (slot_details M s e r slot).1
    have rk := (of_decide_eq_true switch).2
    have len := bundles_length M ∅ ∅ (Function.update x e true) k s
    have filter_le : extraRank M s r ≤ r.upper.length := List.length_filter_le _ _
    have inside : (M.slow∩labels (lowState M s r).history).card+(extraRank M s r+1)≤2*M.serviceCap := by
      change r.upper.length≤k at len
      omega
    have bd := bounded_response_weight hp h1 (members M c).card _ M.serviceCap inside (limit c)
    change |(↑(members M c).card:ℝ)/survivalFactor p (members M c).card ((M.slow∩labels (lowState M s r).history).card+(extraRank M s r+1))|≤_
    rw [abs_of_nonneg bd.1]
    exact bd.2

theorem live_cubic_sum (M : Model V C) (s : State V C) (e : Sym2 V) (r : PrefixRecord V C) :
    (∑ c∈liveComponents M s e r,((physicalBlock M s e r c).card:ℝ)^3) ≤
      ∑ c : C,((members M c).card:ℝ)^3 := by
  rw [sum_congr rfl (fun c hc => by rw [live_block_card M s e r hc])]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

end GTAll.Service
