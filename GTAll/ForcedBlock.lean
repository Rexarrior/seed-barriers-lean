import GTAll.PhysicalRowBounds
import GTAll.SuccessfulCounts

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype C] in
/-- The selected next upper source, whenever reached prior to step K, is in
    the final capped upper trace. The entire next bundle is included. -/
theorem next_in_cap (M : Model V C) (s : State V C) (b : Edges V) (k : ℕ) (room : k<M.serviceCap)
    {w : Slot V} (win : winner M ∅ b ((bundles M ∅ ∅ b k s).foldl (appendBundle M) s)=some w) :
    ∃ q∈bundles M ∅ ∅ b M.serviceCap s,q.source.vertex=(ofLex w).2 := by
  let P := bundles M ∅ ∅ b k s
  have sub : P <+: bundles M ∅ ∅ b M.serviceCap s := by
    rw [show P=(bundles M ∅ ∅ b M.serviceCap s).take k from trace_cut_fuel M ∅ ∅ b s _ _ room.le]
    exact List.take_prefix _ _
  let state := P.foldl (appendBundle M) s
  have nextOne : ∃ q,next M ∅ ∅ b state=some q ∧ q.source.vertex=(ofLex w).2 := by
    change winner M ∅ b state=some w at win
    simp [next,win]
  obtain ⟨q,take,eq⟩ := nextOne
  have reach := prefix_next_extend M ∅ ∅ b _ s P sub ((bundles_length _ _ _ _ _ _).trans_lt room) take
  exact ⟨q,reach.sublist.subset (List.mem_append_right _ List.mem_cons_self),eq⟩

omit [Fintype C] in
/-- At a switched-on genuinely additional source the forced edge has a used
    lower endpoint. If neither endpoint had transmitted below, the full lower
    record would replay verbatim above and both capped processes would reach
    exactly the same sources. -/
theorem extra_forced_touches_lower (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (e : Sym2 V) (k : ℕ) (room : k<M.serviceCap) (t : ℝ) (deadline : M.deadline=some t)
    (x : Edges V) (u : V)
    (extra : extraSlot M (initial order ∅) e (physicalRecord M (initial order ∅) e k t x)=some u) :
    ∃ v∈labels (fullHistory M order (Function.update x e false) t),v∈e := by
  let s := initial order (∅:Finset C)
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  let r := physicalRecord M s e k t x
  let lo := Function.update x e false
  let up := Function.update x e true
  have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
  obtain ⟨on,absent,w,recordWin,vertex⟩ := slot_details M s e r extra
  have successLow := (physical_switch M order e k t x).mp on
  have eq := upper_slot_predictable A M s e (Fintype.card V+1) k x
  change winner M ∅ up (upState M s r)=rowSlot M s e r at eq
  obtain ⟨q,hq,src⟩ := next_in_cap M s up k room (eq.trans recordWin)
  by_contra no
  have free : e∉readEdges A (fullHistory M order lo t) := fun h => no ((mem_filter.mp h).2)
  have same := force_unread_same_trace A ga ∅ ∅ x e (Fintype.card V+1) s free
  have hEq : fullHistory M order up t=fullHistory M order lo t :=
    congrArg (fun Q : List (Bundle V C) => (Q.foldl (appendBundle M) s).history) same
  have successUp : ¬crossesCaps M order up t := by simpa only [crossesCaps,hEq] using successLow
  have capEq := original_full_agreement M g order unique fixed up t deadline successUp
  have member := preceding_source M s hq
  rw [capEq] at member
  have inH : q.source∈fullHistory M order lo t := hEq ▸ member
  exact absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q.source,inH,src.trans vertex⟩))

/-- No deterministic forced bit is mistaken for a fresh Bernoulli entry
    contact in the physical martingale increment. -/
theorem live_block_excludes_forced (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (e : Sym2 V) (k : ℕ) (room : k<M.serviceCap) (t : ℝ) (deadline : M.deadline=some t)
    (x : Edges V) (c : C) :
    let s := initial order ∅
    let r := physicalRecord M s e k t x
    c∈liveComponents M s e r → e∉physicalBlock M s e r c := by
  let s := initial order (∅:Finset C)
  let r := physicalRecord M s e k t x
  let A := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  change c∈liveComponents M s e r → _
  intro live edge
  change e∈physicalBlock M s e r c at edge
  cases h : extraSlot M s e r with
  | none => simp [liveComponents,h] at live
  | some u =>
    obtain ⟨v,cv,eq⟩ := mem_map.mp (show e∈(members M c).map (edgeAt u) from by simpa [physicalBlock,h] using edge)
    obtain ⟨w,used,touches⟩ := extra_forced_touches_lower M g order unique fixed e k room t deadline x u h
    rw [←eq] at touches
    have ga : Geometry A := ⟨g.slow,g.walk_mem,g.walk_nodup⟩
    have valid := valid_prefix A ga ∅ ∅ (Function.update x e false) (Fintype.card V+1) s
      (initial_valid A order ∅ unique fixed) r.lower List.prefix_rfl
    have status : c∉(lowState M s r).seen ∧ c∉(upState M s r).seen ∧ ¬recordRoot M e (labels (lowState M s r).history) c := by simpa [liveComponents,h] using live
    rcases Sym2.mem_iff.mp touches with rfl | rfl
    · exact (slot_details M s e r h).2.1 used
    · obtain ⟨a,mem,eq'⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
      exact status.1 (valid.seen a mem c (eq'.symm ▸ (mem_filter.mp cv).2))

end GTAll.Service
