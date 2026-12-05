import GTAll.InterleavedLaw

namespace GTAll.Marks
open Finset MeasureTheory
open Classical
variable {I J : Type*} [Fintype I] [DecidableEq I]

abbrev CellHistory (I J : Type*) := List (RoutedCell I (J ⊕ I))

/-- Use the next requested output when still empty. If the active
    scheduler is exhausted, the remaining output positions can be filled
    in any fixed order without reading additional scientific edges. -/
noncomputable def nextEmpty (h : CellHistory I J) (want : I) :=
  if want∉h.map RoutedCell.dst then want
  else if spare : ∃ i,i∉h.map RoutedCell.dst then Classical.choose spare else want

private theorem empty_fresh (h : CellHistory I J) (want : I) (before : h.length<Fintype.card I) :
    nextEmpty h want∉h.map RoutedCell.dst := by
  have spare : ∃ i,i∉h.map RoutedCell.dst := by
    by_contra! covers
    have eq : (h.map RoutedCell.dst).toFinset=univ := by ext i; simp [covers]
    have le := List.toFinset_card_le (h.map RoutedCell.dst)
    rw [eq,card_univ,List.length_map] at le; omega
  unfold nextEmpty
  split <;> rename_i chosen
  · exact chosen
  · exact Classical.choose_spec spare

/-- On an irrelevant cell, or on a requested repeat of a real address,
    use its own independent private bit. This constructor gives a product
    law without freshness assumptions on the proposed scheduling rule. -/
noncomputable def fillCell (want : CellHistory I J → I)
    (request : CellHistory I J → I → Option J) (h : CellHistory I J) : I × (J ⊕ I) :=
  let i := nextEmpty h (want h)
  (i, match request h i with
    | none => Sum.inr i
    | some e => if Sum.inl e∈h.map RoutedCell.src then Sum.inr i else Sum.inl e)

private theorem private_owner (want : CellHistory I J → I) (request : CellHistory I J → I → Option J)
    (x : I → J ⊕ I → Bool) (k : ℕ) (a : RoutedCell I (J ⊕ I))
    (mem : a∈routed (fillCell want request) x k) (i : I) (priv : a.src=Sum.inr i) : a.dst=i := by
  induction k with
  | zero => simp [routed] at mem
  | succ k ih =>
    rcases List.mem_append.mp mem with old | last
    · exact ih old
    · obtain rfl := List.mem_singleton.mp last
      dsimp only at priv ⊢
      unfold fillCell at priv ⊢
      dsimp only at priv ⊢
      split at priv
      · exact Sum.inr.inj priv
      · split at priv
        · exact Sum.inr.inj priv
        · contradiction

theorem completed_cell_fresh (want : CellHistory I J → I) (request : CellHistory I J → I → Option J)
    (x : I → J ⊕ I → Bool) (k : ℕ) (room : k≤Fintype.card I) :
    let h := routed (fillCell want request) x k
    (h.map RoutedCell.dst).Nodup ∧ (h.map RoutedCell.src).Nodup := by
  induction k with
  | zero => simp [routed]
  | succ k ih =>
    let h := routed (fillCell want request) x k
    let i := nextEmpty h (want h)
    let out := fillCell want request h
    have len : h.length=k := routed_trace_length _ _ _
    have fresh : i∉h.map RoutedCell.dst := empty_fresh h _ (by omega)
    have own : Sum.inr i∉h.map RoutedCell.src := by
      intro yes
      obtain ⟨a,ha,hit⟩ := List.mem_map.mp yes
      exact fresh (List.mem_map.mpr ⟨a,ha,private_owner want request x k a ha i hit⟩)
    have other : out.2∉h.map RoutedCell.src := by
      dsimp only [out,fillCell]
      cases w : request h i with
      | none => simpa only [show nextEmpty h (want h)=i from rfl,w] using own
      | some e =>
        change (if Sum.inl e∈h.map RoutedCell.src then Sum.inr i else Sum.inl e)∉h.map RoutedCell.src
        split
        · exact own
        · assumption
    obtain ⟨d,s⟩ := ih (by omega)
    change ((h++[(⟨out.1,out.2,x out.1 out.2⟩ : RoutedCell I (J ⊕ I))]).map RoutedCell.dst).Nodup ∧
      ((h++[(⟨out.1,out.2,x out.1 out.2⟩ : RoutedCell I (J ⊕ I))]).map RoutedCell.src).Nodup
    simp only [List.map_append,List.map_cons,List.map_nil]
    exact ⟨List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,d⟩),
      List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨other,s⟩)⟩

/-- Joint independent law for every pair of predictable scientific
    and padding policies; the proof counts all attained histories. -/
theorem completed_cell_product [Fintype J] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (want : CellHistory I J → I) (request : CellHistory I J → I → Option J) :
    (Measure.pi (fun _ : J ⊕ I => μ)).map (fun x =>
      unpackRouted (readRouted (fillCell want request) x (Fintype.card I)))=Measure.pi (fun _ : I => μ) := by
  apply interleaved_product
  · intro x; exact (completed_cell_fresh want request x _ le_rfl).1
  · intro y; exact (completed_cell_fresh want request (fun i _ => y i) _ le_rfl).2

end GTAll.Marks
