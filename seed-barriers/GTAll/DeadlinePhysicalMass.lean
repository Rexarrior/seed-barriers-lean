import GTAll.DeadlinePhysicalColumns
import GTAll.CountedSources

namespace GTAll.Service
open Finset
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private theorem checkpoint_partition (M : Model V C) (g : Geometry M) (b : Edges V)
    (s : State V C) (valid : Valid M s) (closed : ClosedState M b s)
    (partition : ∀ v,M.component v=none → v∈M.slow) :
    s.history.length=(M.slow∩labels s.history).card+∑ c∈s.seen,(members M c).card := by
  let H := labels s.history
  let O := s.seen.biUnion (members M)
  have eq : H=(M.slow∩H)∪O := by
    ext v
    constructor
    · intro hv
      by_cases slow : v∈M.slow
      · exact mem_union_left _ (mem_inter.mpr ⟨slow,hv⟩)
      · cases comp : M.component v with
        | none => exact (slow (partition v comp)).elim
        | some c =>
          obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          exact mem_union_right _ (mem_biUnion.mpr ⟨c,valid.seen e he c (eq ▸ comp),
            mem_filter.mpr ⟨mem_univ _,comp⟩⟩)
    · intro hv
      rcases mem_union.mp hv with slow|ord
      · exact (mem_inter.mp slow).2
      · obtain ⟨c,seen,mem⟩ := mem_biUnion.mp ord
        exact closed.1 c seen v (mem_filter.mp mem).2
  have disj : Disjoint (M.slow∩H) O := Finset.disjoint_left.mpr (fun v slow ord => by
    obtain ⟨c,_,mem⟩ := mem_biUnion.mp ord
    have m := (mem_filter.mp mem).2
    rw [g.slow v (mem_inter.mp slow).1] at m; contradiction)
  have parts : s.seen.toSet.PairwiseDisjoint (members M) := by
    intro c _ d _ neq
    exact Finset.disjoint_left.mpr (fun v hc hd => neq (Option.some.inj
      ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2)))
  have len : H.card=s.history.length := (List.toFinset_card_of_nodup valid.unique).trans (List.length_map _)
  exact len.symm.trans ((congrArg Finset.card eq).trans ((card_union_of_disjoint disj).trans
    (congrArg (fun x => (M.slow∩H).card+x) (card_biUnion parts))))

/-- At every physical rank the total mass equals the number of reached
outside services plus the sizes of the seeded or U-hit components,
including cycles and every last-bundle completion. The full original
history determines each U row on its previously inactive components. -/
theorem physical_completed_rank_mass [Fintype C] (M : Model V C) (g : Geometry M)
    (partition : ∀ v,M.component v=none → v∈M.slow) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (f : ℕ) (pad : ℕ → V → Bool) :
    let s := initial order ∅
    let qs := bundles M ∅ ∅ b f s
    let a := qs.foldl (appendBundle M) s
    a.history.length=qs.length+∑ c : C,if c∈s.seen ∨
      ∃ row∈physicalUColumns M b pad f s,∃ v,M.component v=some c ∧ row v=true
      then (members M c).card else 0 := by
  let s := initial order (∅ : Finset C)
  let qs := bundles M ∅ ∅ b f s
  let a := qs.foldl (appendBundle M) s
  have valid := initial_valid M order ∅ unique fixed
  have ok : Valid M a := valid_prefix M g ∅ ∅ b f s valid qs List.prefix_rfl
  have closed : ClosedState M b a := final_closed M g ∅ b f s (initial_closed M order b fixed complete g)
  have parts := checkpoint_partition M g b a ok closed partition
  have trace : M.slow∩labels a.history=labels (qs.map Bundle.source) := by
    simpa [a,qs,s,initial_no_slow M g order fixed ∅] using exactly_slow_sources M g ∅ ∅ b f s
  have distinct := service_counts_distinct M g ∅ ∅ b f s valid
  have uq : ((qs.map Bundle.source).map Event.vertex).Nodup := by simpa [qs,List.map_map,Function.comp_def] using distinct
  rw [trace,labels,List.toFinset_card_of_nodup uq,List.length_map,List.length_map] at parts
  change a.history.length=qs.length+_
  rw [parts]
  congr 1
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext c
  exact (physical_completed_component_entry M b pad f s scan c).trans (by simp [s])

end GTAll.Service
