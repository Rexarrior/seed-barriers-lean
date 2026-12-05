import GTAll.QuenchedDeadlineWordField
import GTAll.DeadlinePhysicalPrefix
import GTAll.MixedEdgePrefix
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private theorem entry_at_prefix (M : Model V C) (H : ℕ) (rows pre : List (V → Bool))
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

/-- Read the numerical-deadline component flags on the very same unlimited
completed word used in the terminal comparison. The word need only contain
the observed physical rank. Later real edge bits may depend on the terminal
event. The statement holds for every filler and does not use independence. -/
theorem unlimited_completed_deadline_entries (M : Model V C) (g : Geometry M) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (τ : ℝ) (f : ℕ) (fill : PhysicalCell V f (Fintype.card V) → Bool) :
    let N := Fintype.card V
    let U := {withCaps M N (N+1) with deadline:=none}
    let s := initial order (∅ : Finset C)
    let st := fullState M order b τ
    let h := (M.slow∩labels st.history).card
    let W := wordColumns U (physicalWord U b f N s fill)
    h≤f → ∀ c,c∈st.seen ↔ c∈s.seen ∨ columnTime f (members M c).card (W c)≤h := by
  intro N U s st h W room c
  let D := through U τ
  let qs := bundles D ∅ ∅ b (N+1) s
  let all := bundles U ∅ ∅ b (N+1) s
  have geo : Geometry D := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  have cnt := capped_source_count D geo order uniq fixed b
  change (upperSources D order b).card=(qs.foldl (appendBundle U) s).services ∧
    M.slow∩labels st.history=upperSources D order b at cnt
  have len : h=qs.length := by
    change (M.slow∩labels st.history).card=_
    rw [cnt.2,cnt.1,final_service_count]
    exact Nat.zero_add _
  have sub : qs<+:all := by
    have dt := physical_deadline_takeWhile U rfl ∅ ∅ b (N+1) s τ
    change qs=all.takeWhile _ at dt
    rw [dt]
    exact List.takeWhile_prefix _
  have fuel : h≤N+1 := len.trans_le (bundles_length D ∅ ∅ b _ s)
  have eq : bundles U ∅ ∅ b h s=qs := by
    rw [trace_cut_fuel U ∅ ∅ b s (N+1) h fuel,len]
    exact (List.prefix_iff_eq_take.mp sub).symm
  let pre := physicalUColumns U b (uPrivate fill) h s
  let rows := physicalUColumns U b (uPrivate fill) f s
  have both := physical_completed_columns_prefix U b (uPrivate fill) f h s room
  have plen : pre.length=h := both.2.trans ((congrArg List.length eq).trans len.symm)
  have pref : pre<+:rows := by rw [show pre=rows.take h from both.1]; exact List.take_prefix _ _
  have hit := entry_at_prefix U f rows pre pref (plen.trans_le room) (fun i => uPrivate fill i.val) c
  change columnTime f (members M c).card (W c)≤pre.length ↔ _ at hit
  rw [plen] at hit
  have atRank := physical_completed_component_entry U b (uPrivate fill) h s scan c
  rw [eq] at atRank
  exact atRank.trans (or_congr_right hit.symm)

end GTAll.Service
