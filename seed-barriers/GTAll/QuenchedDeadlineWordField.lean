import GTAll.DeadlinePhysicalRows
import GTAll.SuccessfulCounts
import GTAll.ComponentTime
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




/-- On physical success, each component's actual flag at the deadline is the
seed flag or a first hit in the completed original rows at the true service
rank. This identity holds for every choice of the auxiliary completion bits. -/
theorem original_deadline_word_entries (M : Model V C) (g : Geometry M) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (τ : ℝ) (deadline : M.deadline=some τ)
    (ok : ¬crossesCaps M order b τ) (fill : PhysicalCell V M.serviceCap (Fintype.card V) → Bool) :
    let s := initial order ∅
    let st := fullState M order b τ
    let h := (M.slow∩labels st.history).card
    let U := wordColumns M (physicalWord M b M.serviceCap (Fintype.card V) s fill)
    ∀ c,c∈st.seen ↔ c∈s.seen ∨ columnTime M.serviceCap (members M c).card (U c)≤h := by
  intro s st h U c
  let q := bundles M ∅ ∅ b M.serviceCap s
  let a := q.foldl (appendBundle M) s
  let rows := physicalUColumns M b (uPrivate fill) M.serviceCap s
  have eq : a=st := congrArg (fun qs => qs.foldl (appendBundle M) s)
    (original_full_agreement M g order uniq fixed b τ deadline ok)
  have cnt := capped_source_count M g order uniq fixed b
  change (upperSources M order b).card=a.services ∧ M.slow∩labels a.history=upperSources M order b at cnt
  have rank : h=q.length := by
    change (M.slow∩labels st.history).card=_
    rw [←eq,cnt.2,cnt.1,final_service_count]
    exact Nat.zero_add _
  have len : rows.length=q.length := (physical_completed_columns_prefix M b (uPrivate fill)
    M.serviceCap M.serviceCap s le_rfl).2
  have room : rows.length≤M.serviceCap := len.trans_le (bundles_length M ∅ ∅ b _ s)
  have hit := entry_at_prefix M M.serviceCap rows rows List.prefix_rfl room (fun i => uPrivate fill i.val) c
  change columnTime M.serviceCap (members M c).card (U c)≤rows.length ↔ _ at hit
  rw [len,←rank] at hit
  have physical := physical_completed_component_entry M b (uPrivate fill) M.serviceCap s scan c
  change c∈a.seen ↔ c∈s.seen ∨ ∃ row∈rows,∃ v,M.component v=some c ∧ row v=true at physical
  rw [eq] at physical
  exact physical.trans (or_congr_right hit.symm)

variable [Fintype C]

/-- Exact representation of the full physical normalized field at the random
service rank, simultaneously in the graph and the full private filler. -/
theorem original_deadline_word_field (M : Model V C) (g : Geometry M) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (τ : ℝ) (deadline : M.deadline=some τ)
    (ok : ¬crossesCaps M order b τ) (fill : PhysicalCell V M.serviceCap (Fintype.card V) → Bool) (p α : ℝ) :
    let s := initial order ∅
    let h := (M.slow∩labels (fullHistory M order b τ)).card
    let U := wordColumns M (physicalWord M b M.serviceCap (Fintype.card V) s fill)
    originalField M order b τ p α=α*∑ c,(if c∈s.seen then 0 else ((members M c).card:ℝ))*
      normalizedEntry p (members M c).card h (if columnTime M.serviceCap (members M c).card (U c)≤h then 1 else 0) := by
  intro s h U
  have entries := original_deadline_word_entries M g order uniq fixed scan b τ deadline ok fill
  change α*(∑ c∈univ \ s.seen,(members M c).card*normalizedEntry p _ h
    (if c∈(fullState M order b τ).seen then 1 else 0))=_
  apply congrArg (α*·)
  have ident : univ \ s.seen=univ.filter (fun c => c∉s.seen) := by ext c; simp
  rw [ident,sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases seed : c∈s.seen
  · simp [seed]
  · have entry : c∈(fullState M order b τ).seen ↔ columnTime M.serviceCap _ (U c)≤h :=
      (entries c).trans (or_iff_right seed)
    simp [seed,entry]
end GTAll.Service
