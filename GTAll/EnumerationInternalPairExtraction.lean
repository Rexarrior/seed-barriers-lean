import GTAll.EnumerationClosedStubPrice
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- For a fixed physical matching extract exactly k of its undirected
pairs from any closed subset containing at least 2k ends. -/
theorem extract_closed_pairs (f : Perfect E) (k : ℕ) (U : Finset E)
    (closed : ∀ x∈U,f.val x∈U) (room : 2*k≤U.card) :
    ∃ W⊆U,W.card=2*k ∧ ∀ x∈W,f.val x∈W := by
  classical
  induction k generalizing U with
  | zero => exact ⟨∅,empty_subset _,by simp,fun _ hx => (not_mem_empty _ hx).elim⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<U.card)
    let y := f.val x
    have hy : y∈U := closed x hx
    have yx : y≠x := f.property.moves x (mem_univ _)
    have rev : f.val y=x := f.property.reverse x (mem_univ _)
    let V := (U.erase x).erase y
    have vy : y∈U.erase x := mem_erase.mpr ⟨yx,hy⟩
    have card : V.card=U.card-2 := by
      dsimp only [V]; rw [card_erase_of_mem vy,card_erase_of_mem hx]; omega
    have stays (u : E) (hu : u∈V) : f.val u∈V := by
      obtain ⟨uy,ne⟩ := mem_erase.mp hu
      obtain ⟨ux,inside⟩ := mem_erase.mp ne
      have not_y : f.val u≠y := fun h => ux ((f.property.reverse u (mem_univ _)).symm.trans ((congrArg f.val h).trans rev))
      have not_x : f.val u≠x := fun h => uy ((f.property.reverse u (mem_univ _)).symm.trans (congrArg f.val h))
      exact mem_erase.mpr ⟨not_y,mem_erase.mpr ⟨not_x,closed u inside⟩⟩
    obtain ⟨W,wv,wcount,ws⟩ := ih V stays (by omega)
    have wu : W⊆U := fun u hu => (mem_erase.mp (mem_erase.mp (wv hu)).2).2
    have wx : x∉W := fun h => (mem_erase.mp (mem_erase.mp (wv h)).2).1 rfl
    have wy : y∉W := fun h => (mem_erase.mp (wv h)).1 rfl
    refine ⟨insert x (insert y W),insert_subset hx (insert_subset hy wu),?_,?_⟩
    · rw [card_insert_of_not_mem (by simpa only [mem_insert] using not_or_intro yx.symm wx),
        card_insert_of_not_mem wy,wcount]; omega
    · intro u hu
      rcases mem_insert.mp hu with eq | next
      · rw [eq]; exact mem_insert_of_mem (mem_insert_self ..)
      · rcases mem_insert.mp next with eq | h
        · rw [eq,rev]; exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_insert_of_mem (ws u h))

/-- Physical upper tail for internally matched ends of a fixed vertex
stub set U. The price sums only over ordinary subsets of U and accounts
for arbitrary dependencies between all matched ends. -/
theorem original_internal_stub_count_price [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (U : Finset E) (k : ℕ) (room : 2*k≤U.card) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    P.real {f : Perfect E | 2*k≤(U.filter (fun x => f.val x∈U)).card} ≤
      (U.card.choose (2*k):ℝ)*(((2*k:ℕ):ℝ)/Fintype.card E)^k := by
  classical
  intro P
  let C (W : Finset E) := {f : Perfect E | ∀ x∈W,f.val x∈W}
  let F := U.powersetCard (2*k)
  have cover : {f : Perfect E | 2*k≤(U.filter (fun x => f.val x∈U)).card} ⊆ ⋃ W∈F,C W := by
    intro f enough
    let T := U.filter fun x => f.val x∈U
    have closed (x) (hx : x∈T) : f.val x∈T :=
      mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [f.property.reverse x (mem_univ _)]; exact (mem_filter.mp hx).1⟩
    obtain ⟨W,ws,card,done⟩ := extract_closed_pairs f k T closed enough
    exact Set.mem_iUnion.mpr ⟨W,Set.mem_iUnion.mpr ⟨mem_powersetCard.mpr ⟨ws.trans (filter_subset ..),card⟩,done⟩⟩
  obtain ⟨p,hp⟩ := perfect_card_even (Classical.choice (inferInstance : Nonempty (Perfect E)))
  have cap := room.trans (card_le_univ U)
  have total : Fintype.card E=2*(k+(p-k)) := by omega
  have each (W) (h : W∈F) : P.real (C W) ≤ (((2*k:ℕ):ℝ)/Fintype.card E)^k := by
    have sz := (mem_powersetCard.mp h).2
    simpa only [sz] using original_subset_internal_matching_price W k (p-k) sz total
  refine (measureReal_mono (μ:=P) cover).trans ((measureReal_biUnion_finset_le F C).trans ?_)
  exact (sum_le_sum each).trans_eq (by simp only [sum_const,nsmul_eq_mul,F,card_powersetCard])
end GTAll.Enumeration
