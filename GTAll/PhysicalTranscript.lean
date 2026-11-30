import GTAll.GlobalLabels

namespace GTAll.Clocks

open Finset GTAll.Pairing

/-- Deterministic bridge: the race tree consumes the very same labels and
    original timestamps as the schedule computed from the sorted global clocks. -/
theorem trace_matches_schedule {E H : Type*} [DecidableEq E] (reserve : H → Finset E → E)
    (update : H → E → E → H) (valid : ∀ h (s : Finset E),s.Nonempty → reserve h s∈s)
    (time : E → ℝ) (inj : Function.Injective time) (k : ℕ) (h : H) (labels : Fin (endCount k) ↪ E)
    (l : List E) (hl : l∈orders (population labels)) (sorted : l.Pairwise (fun x y => time x≤time y)) (u : ℝ) :
    decodeTrace reserve update valid k h labels
      (runTree k (globalTree reserve update valid k h labels) (fun i => time (labels i)-u))=
    withGaps time u (schedule reserve update k h l) := by
  induction k generalizing h l u with
  | zero => rfl
  | succ k ih =>
    let a := localReservation reserve valid h labels
    let x := fun i => time (labels i)-u
    let j := firstWinner a x
    let ra := labels a
    let win := labels (a.succAbove j)
    let next := removeLabel (removeLabel labels a) j
    have raeq : ra=reserve h l.toFinset := by
      rw [(mem_orders.mp hl).2]; exact localReservation_spec reserve valid h labels
    have ar := erase_order hl ra
    have wvalid : win∈(population labels).erase ra := mem_erase.mpr
      ⟨fun eq => a.succAbove_ne j (labels.injective eq),mem_map.mpr ⟨a.succAbove j,mem_univ _,rfl⟩⟩
    have inl : win∈l.erase ra := by rw [←List.mem_toFinset,(mem_orders.mp ar).2]; exact wvalid
    cases erased : l.erase ra with
    | nil => simp [erased] at inl
    | cons w q =>
      rw [erased] at ar
      have so := sorted.erase ra
      rw [erased,List.pairwise_cons] at so
      have wmem : w∈(population labels).erase ra := by rw [←(mem_orders.mp ar).2]; simp
      obtain ⟨i,_,hi⟩ := mem_map.mp (mem_erase.mp wmem).2
      obtain ⟨ii,eq⟩ := (Fin.exists_succAbove_eq_iff (x:=a) (y:=i)).mpr (fun t => (mem_erase.mp wmem).1 (hi ▸ congrArg labels t))
      have low := winner_is_min a x ii
      change time win-u≤time (labels (a.succAbove ii))-u at low
      rw [eq,hi] at low
      have le : time w≤time win := by
        rw [erased,List.mem_cons] at inl
        exact inl.elim (fun id => id ▸ le_rfl) (so.1 win)
      have equal : w=win := inj (by linarith)
      rw [equal] at ar erased
      have opts : q∈orders (population next) := by
        rw [show population next=((population labels).erase ra).erase win from
          (population_erase _ _).trans (congrArg (fun s : Finset E => s.erase win) (population_erase labels a))]
        exact (cons_order wvalid).mp ar
      have shifted : remainingGaps a j x=(fun i => time (next i)-time win) := by
        funext i
        change (time (labels (a.succAbove (j.succAbove i)))-u)-(time win-u)=_
        change _=time (labels (a.succAbove (j.succAbove i)))-time win
        ring
      have rec := ih (update h ra win) next q opts so.2 (time win)
      change ((ra,win),time win-u)::decodeTrace reserve update valid k (update h ra win) next
          (runTree k (globalTree reserve update valid k (update h ra win) next) (remainingGaps a j x))=_
      rw [shifted,rec]
      change _=withGaps time u (match l.erase (reserve h l.toFinset) with
        | [] => [] | w::t => (reserve h l.toFinset,w)::schedule reserve update k (update h (reserve h l.toFinset) w) t)
      rw [←raeq,erased]; rfl

end GTAll.Clocks
