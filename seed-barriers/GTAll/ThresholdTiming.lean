import GTAll.FullDeadline

namespace GTAll.Service

open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] [LinearOrder V] in
/-- Truncating a chronological history at a numerical time is a prefix,
    including the complete final tie class. -/
theorem before_time_prefix (H : List (Event V)) (t : ℝ)
    (sorted : H.Pairwise (fun a b => a.time≤b.time)) :
    H.filter (fun e => decide (e.time≤t)) <+: H := by
  induction H with
  | nil => simp
  | cons e H ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp sorted
    by_cases within : e.time≤t
    · simpa [within] using (List.cons_prefix_cons.mpr ⟨rfl,ih tail⟩ : e :: _ <+: e :: H)
    · have empty : H.filter (fun a => decide (a.time≤t))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp [not_le.mpr (lt_of_lt_of_le (lt_of_not_ge within) (all a ha))]
      simp [within,empty]

omit [Fintype V] in
/-- Any set of threshold-many distinct present neighbors served by t is
    sufficient for a nonseed's physical threshold birth by t. The set need
    not be the actual first completing parents in the second graph. -/
theorem enough_before_birth (S : Finset V) (r : V → ℕ) (b : Edges V) (H : List (Event V))
    (u : V) (t : ℝ) (nonseed : u∉S) (positive : 0<r u)
    (chron : H.Pairwise (fun a b => a.time≤b.time)) (P : Finset V) (count : r u ≤ P.card)
    (served : ∀ v∈P,∃ e∈H,e.vertex=v ∧ e.time≤t ∧ b s(u,v)=true) :
    ∃ z≤t,birth S r b H u=some z := by
  classical
  let early := H.filter fun e => decide (e.time≤t)
  let A := early.filter fun e => b s(u,e.vertex)
  have cover : P ⊆ labels A := by
    intro v hv
    obtain ⟨e,he,eq,ht,edge⟩ := served v hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨he,decide_eq_true ht⟩,by simpa only [eq] using edge⟩,eq⟩)
  have size : r u≤A.length := count.trans ((card_le_card cover).trans
    (by simpa [labels] using List.toFinset_card_le (A.map Event.vertex)))
  have full : (parents r b early u).length=r u := by
    change (A.take (r u)).length=r u
    simp only [List.length_take,min_eq_left size]
  have nonempty : parents r b early u ≠ [] := by intro eq; rw [eq] at full; simp at full; omega
  let last := (parents r b early u).getLast nonempty
  have member := List.getLast_mem nonempty
  have le : last.time≤t := by
    have h : last∈early := (List.mem_filter.mp (List.mem_of_mem_take member)).1
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have born : birth S r b early u=some last.time := by
    simp [birth,nonseed,full,List.getLast?_eq_getLast_of_ne_nil nonempty,last]
  obtain ⟨Δ,rest⟩ := before_time_prefix H t chron
  change early++Δ=H at rest
  exact ⟨last.time,le,rest ▸ persist_birth S r b early Δ u born⟩

end GTAll.Service
