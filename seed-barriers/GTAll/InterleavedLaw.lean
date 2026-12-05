import GTAll.InterleavedCells
import GTAll.MarkArray

namespace GTAll.Marks
open Finset MeasureTheory
open Classical
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
/-- Independent output cells even when the next output index as well as the
    input address is chosen after earlier answers. Each completed input uses
    all output addresses once; input addresses need be distinct only along
    the history reconstructed from each individual target word. -/
theorem interleaved_product (μ : Measure Bool) [IsProbabilityMeasure μ]
    (pick : List (RoutedCell I J) → I × J)
    (dst : ∀ value : I → J → Bool,((routed pick value (Fintype.card I)).map RoutedCell.dst).Nodup)
    (src : ∀ y : I → Bool,((targetRouted pick y (Fintype.card I)).map RoutedCell.src).Nodup) :
    let n := Fintype.card I
    (Measure.pi (fun _ : J => μ)).map (fun x => unpackRouted (readRouted pick x n)) = Measure.pi (fun _ : I => μ) := by
  let n := Fintype.card I
  let read x := unpackRouted (readRouted pick x n)
  let P := Measure.pi (fun _ : J => μ)
  let Q := Measure.pi (fun _ : I => μ)
  apply Measure.ext_of_singleton
  intro y
  let T := targetRouted pick y n
  have full : (T.map RoutedCell.dst).toFinset=univ := by
    apply eq_univ_of_card
    have nd : (T.map RoutedCell.dst).Nodup := dst _
    rw [List.toFinset_card_of_nodup nd,List.length_map]
    exact routed_trace_length pick _ n
  have find (i : I) : ∃ a∈T,a.dst=i := List.mem_map.mp (List.mem_toFinset.mp (full ▸ mem_univ i))
  let a (i : I) := Classical.choose (find i)
  have used (i : I) : a i∈T ∧ (a i).dst=i := Classical.choose_spec (find i)
  let take : I ↪ J := ⟨fun i => (a i).src,fun i j h => by
    have eq : a i=a j := List.inj_on_of_nodup_map (src y) (used i).1 (used j).1 h
    exact (used i).2.symm.trans ((congrArg RoutedCell.dst eq).trans (used j).2)⟩
  let copy (x : J → Bool) (i : I) := x (take i)
  have static : P.map copy=Q := independent_subset μ take
  have fiber : read ⁻¹' {y}=copy ⁻¹' {y} := by
    ext x
    change read x=y ↔ copy x=y
    have how : read x=y ↔ ∀ b∈T,x b.src=y b.dst := routed_output_fiber pick x y dst
    rw [how]
    constructor
    · intro matchBits
      funext i
      exact (matchBits _ (used i).1).trans (congrArg y (used i).2)
    · intro eql b hb
      have eq : a b.dst=b := List.inj_on_of_nodup_map (dst _) (used b.dst).1 hb (used b.dst).2
      have yes := congrFun eql b.dst
      change x (a b.dst).src=y b.dst at yes
      simpa only [eq] using yes
  change P.map read {y}=Q {y}
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),fiber,
    ←Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),static]

end GTAll.Marks
