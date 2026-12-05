import GTAll.ConditionalHistoryMix

namespace GTAll.Clocks
open GTAll.Pairing GTAll.Enumeration MeasureTheory Finset GTAll.ClockQueue Set
open scoped Classical
set_option autoImplicit false

theorem rank_sections {n : ℕ} (B : Equiv.Perm (Fin n) → Set (Fin n → ℝ)) (mb : ∀ q,MeasurableSet (B q)) :
    MeasurableSet {w | w∈B (Tuple.sort w)} := by
  have eq : {w | w∈B (Tuple.sort w)}=⋃ q,rankCell q ∩ B q := by
    ext w
    constructor
    · intro h; exact mem_iUnion.mpr ⟨Tuple.sort w,rfl,h⟩
    · intro h; obtain ⟨q,eq,h⟩ := mem_iUnion.mp h
      change Tuple.sort w=q at eq; simpa [eq] using h
  rw [eq]; exact MeasurableSet.iUnion (fun q => (rank_cell_measurable q).inter (mb q))

theorem clock_cut_sections {n : ℕ} (p : List (Fin n × Fin n)) (h : ℝ)
    (B : List (Fin n × Fin n) → Set (Fin n → ℝ)) (mb : ∀ l,MeasurableSet (B l)) :
    MeasurableSet {w | w∈B (p.takeWhile (fun e => decide (w e.2≤h)))} := by
  induction p generalizing B with
  | nil => exact mb []
  | cons x p ih =>
    have cut : MeasurableSet {w : Fin n → ℝ | w x.2≤h} := measurableSet_le (measurable_pi_apply _) measurable_const
    let yes := {w : Fin n → ℝ | w x.2≤h}
    have eq : {w | w∈B ((x::p).takeWhile (fun e => decide (w e.2≤h)))}=
        (yes ∩ {w | w∈B (x::p.takeWhile (fun e => decide (w e.2≤h)))}) ∪ (yesᶜ ∩ B []) := by
      ext w; by_cases a : w x.2≤h <;> simp [yes,a]
    rw [eq]; exact (cut.inter (ih (fun l => B (x::l)) (fun l => mb (x::l)))).union (cut.compl.inter (mb []))

theorem clock_assignment_sections {L Ω : Type*} [MeasurableSpace L] [Countable L] [MeasurableSingletonClass L]
    [MeasurableSpace Ω] (B : L → Set Ω) (mb : ∀ l,MeasurableSet (B l)) :
    MeasurableSet {w : L × Ω | w.2∈B w.1} := by
  have eq : {w : L × Ω | w.2∈B w.1}=⋃ l,({l}:Set L) ×ˢ B l := by ext w; simp
  rw [eq]; exact MeasurableSet.iUnion (fun l => (measurableSet_singleton l).prod (mb l))

theorem matching_mass_common {k : ℕ} [Nonempty (Fin (endCount k))] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin (endCount k) → V) (R : V → ℕ) (s : Finset V) :
    (clockProduct (endCount k)).real {w | SimpleEnds owner (pairMate (allPairs owner R s k w))}=
      (simpleMates owner).card*((Nat.doubleFactorial (2*k):ℝ)/(endCount k).factorial) := by
  classical
  have eq : {w | SimpleEnds owner (pairMate (allPairs owner R s k w))}=
      ⋃ f∈simpleMates owner,{w | ∀ e∈allPairs owner R s k w,f e.1=e.2} := by
    ext w
    obtain ⟨hm,edge,all⟩ := output_is_pairing owner R s k (endCount_eq k) w
    constructor
    · intro sim; exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨by simpa [simpleMates] using And.intro hm sim,edge⟩⟩
    · intro h; obtain ⟨f,h⟩ := mem_iUnion.mp h
      obtain ⟨member,h⟩ := mem_iUnion.mp h
      have ok := (mem_filter.mp member).2
      change SimpleEnds owner (pairMate (allPairs owner R s k w))
      rw [mate_unique all hm ok.1 edge h]; exact ok.2
  rw [eq]
  exact matching_event_probability (reserveEnd owner R s) (addMark owner R s) (reserve_valid owner R s) k ∅ _
    (endCount_eq k) (fun f hf => ((mem_filter.mp hf).2).1)
end GTAll.Clocks
