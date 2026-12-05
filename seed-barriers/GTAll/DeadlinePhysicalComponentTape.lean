import GTAll.DeadlinePhysicalMass
import GTAll.ExactColumnMean
import GTAll.HybridRanks
import Mathlib.Data.Finset.Sort

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

noncomputable def physicalUTape (M : Model V C) (H : ℕ) (rows : List (V → Bool))
    (after : Fin H → V → Bool) (c : C) : Bits (Fin H × Fin (members M c).card) :=
  fun ij => (rows[ij.1.val]?.getD (after ij.1)) ((members M c).orderEmbOfFin rfl ij.2)

private theorem column_prefix_entry (M : Model V C) (H : ℕ) (rows pre : List (V → Bool))
    (included : pre<+:rows) (room : pre.length≤H) (after : Fin H → V → Bool) (c : C) :
    columnTime H (members M c).card (physicalUTape M H rows after c)≤pre.length ↔
      ∃ row∈pre,∃ v,M.component v=some c ∧ row v=true := by
  obtain ⟨tail,rfl⟩ := included
  let U := physicalUTape M H (pre++tail) after c
  have bit (i : Fin pre.length) (j : Fin (members M c).card) : U (i.castLE room,j)=
      pre[i.val] ((members M c).orderEmbOfFin rfl j) := by
    simp [U,physicalUTape,List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt]
  rw [←not_lt,column_no_hit_iff _ _ _ room]
  constructor
  · intro yes
    push_neg at yes
    obtain ⟨i,j,h⟩ := yes
    let v := (members M c).orderEmbOfFin rfl j
    have mem : v∈members M c := orderEmbOfFin_mem _ _ _
    refine ⟨pre[i.val],List.getElem_mem _,v,(mem_filter.mp mem).2,?_⟩
    change U (i.castLE room,j)≠false at h
    simpa only [bit,Bool.not_eq_false] using h
  · rintro ⟨row,mem,v,hv,hit⟩ no
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have vm : v∈members M c := mem_filter.mpr ⟨mem_univ _,hv⟩
    have range : v∈Set.range ((members M c).orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
    obtain ⟨j,id⟩ := range
    have miss := no (⟨i,hi⟩ : Fin pre.length) j
    change U ((⟨i,hi⟩ : Fin pre.length).castLE room,j)=false at miss
    rw [bit] at miss
    simp only [eq,id,hit] at miss
    contradiction

/-- A single fully indexed U tape gives the exact hybrid mass formula
at every physically reached rank of the stricter trace, even if several
vertices of one component are hit simultaneously. -/
theorem actual_mass_from_full_U [Fintype C] (M : Model V C) (g : Geometry M)
    (partition : ∀ v,M.component v=none → v∈M.slow) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (f k : ℕ) (le : k≤f) (pad : ℕ → V → Bool)
    (post : Fin f → V → Bool) :
    let init := initial order ∅
    let ns := bundles M ∅ ∅ b k init
    let U := physicalUTape M f (physicalUColumns M b pad f init) post
    (ns.foldl (appendBundle M) init).history.length=ns.length+
      ordinaryMass (fun c => (members M c).card) init.seen f U ns.length := by
  let s := initial order (∅ : Finset C)
  let pre := physicalUColumns M b pad k s
  let all := physicalUColumns M b pad f s
  let qs := bundles M ∅ ∅ b k s
  have sub := physical_completed_columns_prefix M b pad f k s le
  have pref : pre<+:all := by change physicalUColumns M b pad k s<+:_; rw [sub.1]; exact List.take_prefix _ _
  have len : pre.length=qs.length := sub.2
  have room : pre.length≤f := len.trans_le ((bundles_length M ∅ ∅ b k s).trans le)
  have test (c) := column_prefix_entry M f all pre pref room post c
  simp only [len] at test
  have model := physical_completed_rank_mass M g partition order unique fixed complete scan b k pad
  apply model.trans
  congr 1
  unfold ordinaryMass
  apply sum_congr rfl
  intro c _
  change (if c∈s.seen ∨ ∃ row∈pre,∃ v,M.component v=some c ∧ row v=true then _ else _) =
    (if c∈s.seen ∨ columnTime f _ (physicalUTape M f all post c)≤qs.length then _ else _)
  by_cases seen : c∈s.seen
  · simp [seen]
  · by_cases hit : columnTime f _ (physicalUTape M f all post c)≤qs.length
    · simp [seen,hit,(test c).mp hit]
    · simp [seen,hit,mt (test c).mpr hit]

end GTAll.Service
