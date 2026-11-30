import GTAll.QuenchedReadBlock
import GTAll.QuenchedIncidentRead
import GTAll.ServiceGraph
namespace GTAll.Service
open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]
open scoped Classical

/-- Addresses of the variable unordered edges incident with a named vertex set. -/
noncomputable def rowAddresses (L D : Finset V) : Finset ↥(randomEdges L) :=
  univ.filter (fun e => ∃ v∈D,v∈e.val)

private theorem original_row_lookup (L D : Finset V) (b : Bits ↥(randomEdges L)) (u v : V) (hv : v∈D) :
    liftFree (randomEdges L) (splice (rowAddresses L D) b (fun _ => false)) s(u,v)=
      liftFree (randomEdges L) b s(u,v) := by
  classical
  by_cases free : s(u,v)∈randomEdges L
  · have included : (⟨s(u,v),free⟩ : ↥(randomEdges L))∈rowAddresses L D :=
      mem_filter.mpr ⟨mem_univ _,v,hv,Sym2.mem_mk_right _ _⟩
    simp only [liftFree,dif_pos free,splice,if_pos included]
  · simp only [liftFree,dif_neg free]

/-- One actual physical bundle selected by a decision tree on the original
free bits. It first determines the service time from the old history, then
reads the selected sender's row for the newly entered components. -/
noncomputable def physicalQueryStep (M : Model V C) (T : Finset V) (blocked : Finset C) (s : State V C) :
    Tree ↥(randomEdges M.slow) (Option (Bundle V C)) :=
  let history := labels s.history
  readBlock (fun _ => false) (fun x =>
    match winner M T (liftFree (randomEdges M.slow) x) s with
    | none => .stop none
    | some w =>
      readBlock (fun _ => false) (fun y => .stop (next M T blocked (liftFree (randomEdges M.slow) y) s))
        (rowAddresses M.slow (insert (ofLex w).2 history)).toList)
    (rowAddresses M.slow history).toList

theorem original_query_step_value (M : Model V C) (T : Finset V) (blocked : Finset C) (s : State V C)
    (b : Bits ↥(randomEdges M.slow)) :
    let x := liftFree (randomEdges M.slow) b
    let history := labels s.history
    let senders := match winner M T x s with | none => history | some w => insert (ofLex w).2 history
    ((physicalQueryStep M T blocked s).run b).2=next M T blocked x s ∧
      ((physicalQueryStep M T blocked s).run b).1⊆rowAddresses M.slow senders := by
  classical
  intro x history senders
  let R (D : Finset V) := rowAddresses M.slow D
  let y (D : Finset V) := liftFree (randomEdges M.slow) (splice (R D) b (fun _ => false))
  have rows {D : Finset V} (cover : history⊆D) : ∀ e∈s.history,∀ u,y D s(u,e.vertex)=x s(u,e.vertex) :=
    fun e he u => original_row_lookup _ _ _ _ _ (cover (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)))
  have choose := winner_from_served_rows M T s (y history) x (rows (Subset.rfl : history⊆history))
  unfold physicalQueryStep
  simp only [read_block_run,Finset.toList_toFinset]
  change winner M T (liftFree (randomEdges M.slow) (splice (rowAddresses M.slow (labels s.history)) b (fun _ => false))) s=winner M T x s at choose
  rw [choose]
  cases hw : winner M T x s with
  | none =>
    simp only [Tree.run,union_empty,next,hw,Option.map_none,senders]
    exact ⟨rfl,Subset.rfl⟩
  | some w =>
    let D := insert (ofLex w).2 history
    have sub : history⊆D := subset_insert _ _
    have ywin := winner_from_served_rows M T s (y D) x (rows sub)
    have equal : next M T blocked (y D) s=next M T blocked x s := by
      apply next_from_source_and_served_rows M T blocked s _ _ (rows sub)
      intro v hv z
      rw [ywin,hw] at hv
      obtain rfl := Option.some.inj hv
      simpa only [Sym2.eq_swap] using original_row_lookup M.slow D b z (ofLex w).2 (mem_insert_self ..)
    have addr : R history⊆R D := by
      intro a ha
      obtain ⟨v,hv,mem⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _,v,sub hv,mem⟩
    simp only [read_block_run,Finset.toList_toFinset,Tree.run,union_empty,senders,hw]
    exact ⟨equal,union_subset addr Subset.rfl⟩
end GTAll.Service
