import GTAll.RowDifference

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def paidRank (M : Model V C) (s : State V C) (r : PrefixRecord V C) :=
  if switched M (labels (lowState M s r).history) then extraRank M s r else 0

omit [Fintype C] in
theorem paid_rank_increment (M : Model V C) (s : State V C) (t : ℝ) (e : Sym2 V) (k : ℕ) (x : Edges V) :
    let r := physicalRecord M s e k t x
    let v := physicalRecord M s e (k+1) t x
    (if (extraSlot M s e r).isSome then (1:ℝ) else 0) = (paidRank M s v:ℝ)-paidRank M s r := by
  let r := physicalRecord M s e k t x
  let v := physicalRecord M s e (k+1) t x
  let a := upState M s r
  let y := Function.update x e true
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  let U := labels (lowState M s r).history
  have lo : v.lower=r.lower := rfl
  have step : v.upper=r.upper++(next M ∅ ∅ y a).toList := next_fixed_index M s y k
  have actual : winner M ∅ y a=rowSlot M s e r := upper_slot_predictable A M s e _ k x
  change (if (extraSlot M s e r).isSome then (1:ℝ) else 0) = (paidRank M s v:ℝ)-paidRank M s r
  have low : labels (lowState M s v).history=U := rfl
  have base : labels (lowState M s r).history=U := rfl
  simp only [paidRank,extraSlot,low,base]
  by_cases on : switched M U=true
  · rw [if_pos on,if_pos on,if_pos on]
    cases w : rowSlot M s e r with
    | none =>
      have stop : next M ∅ ∅ y a=none := by simp [next,actual,w]
      have up : v.upper=r.upper := by simpa [stop] using step
      have eq : extraRank M s v=extraRank M s r := by simp only [extraRank,up,low,base]
      simp [eq]
    | some q =>
      let u := (ofLex q).2
      let Q : Bundle V C := ⟨⟨u,(ofLex q).1,score M.seed M.threshold y a.history u⟩,contacts M.component u y ∅ M.scan a.seen⟩
      have take : next M ∅ ∅ y a=some Q := by simp [next,actual,w,Q,u]
      have up : v.upper=r.upper++[Q] := by simpa [take] using step
      have rank := rank_append M s r v Q lo up
      rw [rank]
      by_cases old : u∈U
      · simp [Q,u,base,show (ofLex q).2∈U from old,Option.filter]
      · simp [Q,u,base,show (ofLex q).2∉U from old,Option.filter]
  · simp [on]

omit [Fintype C] in
theorem rank_at_cap (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (t : ℝ) (e : Sym2 V) (x : Edges V) :
    let s := initial order ∅
    extraRank M s (physicalRecord M s e M.serviceCap t x)=(missingSources M order t e (Function.update x e true)).card := by
  let s := initial order (∅ : Finset C)
  let R j := physicalRecord M s e j t x
  let up := Function.update x e true
  let Q := bundles M ∅ ∅ up M.serviceCap s
  let low := labels (fullHistory M order (Function.update x e false) t)
  let want (v : V) := decide (v∉low)
  have nd := service_counts_distinct M g ∅ ∅ up M.serviceCap s (initial_valid M order ∅ unique fixed)
  let P := Q.map (fun q => q.source.vertex)
  have filterEq : (Q.filter fun q => want q.source.vertex).map (fun q => q.source.vertex) = P.filter want :=
    (List.filter_map (f:=fun q : Bundle V C => q.source.vertex) (p:=want) (l:=Q)).symm
  have form : (Q.filter fun q => want q.source.vertex).length =
      (missingSources M order t e up).card := by
    have fin : missingSources M order t e up = (P.filter want).toFinset := by
      ext v
      simp [missingSources,upperSources,up,ServedBy,low,want,R,P,Q,s,labels,List.mem_filter,List.mem_map,
        Function.update_idem,and_assoc,exists_and_right]
    rw [fin,List.toFinset_card_of_nodup (nd.filter _),←filterEq,List.length_map]
  exact form

omit [Fintype C] in
/-- The number of reached effectful rows equals the rank difference in the
    capped upper list on the lower switch and vanishes when the switch fails. -/
theorem paid_rows_le_missing (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (t : ℝ) (e : Sym2 V) (x : Edges V) :
    let s := initial order ∅
    (∑ j : Fin M.serviceCap,if (extraSlot M s e (physicalRecord M s e j t x)).isSome then (1:ℝ) else 0) ≤
      (missingSources M order t e (Function.update x e true)).card := by
  let s := initial order (∅ : Finset C)
  let R j := physicalRecord M s e j t x
  let N (j : ℕ) : ℝ := paidRank M s (R j)
  have start : N 0=0 := by simp [N,R,paidRank,extraRank,physicalRecord,pairedRecord,bundles]
  have sum := physical_telescope M.serviceCap N
    (fun j => if (extraSlot M s e (R j)).isSome then 1 else 0) start (fun j _ => paid_rank_increment M s t e j x)
  change (∑ j : Fin M.serviceCap,if (extraSlot M s e (R j)).isSome then (1:ℝ) else 0) ≤ _
  rw [sum]
  have whole := rank_at_cap M g order unique fixed t e x
  dsimp only [N,paidRank]
  split
  · exact_mod_cast whole.le
  · exact_mod_cast Nat.zero_le _

end GTAll.Service
