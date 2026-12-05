import GTAll.UniformCompletedPairing

namespace GTAll.Clocks
open Finset MeasureTheory GTAll.ClockQueue GTAll.Pairing

private theorem charged_vertices {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (owner : E → V) (R : V → ℕ) (S : Finset V) (b : Finset E) (rp : ∀ v,0<R v) :
    (active owner R S b).card≤S.card+b.card := by
  have cover : active owner R S b⊆S∪b.image owner := by
    intro v hv
    rcases mem_union.mp hv with seed|marks
    · exact mem_union_left _ seed
    · obtain ⟨e,he⟩ := card_pos.mp ((rp v).trans_le (mem_filter.mp marks).2)
      obtain ⟨inside,same⟩ := mem_filter.mp he
      exact mem_union_right _ (mem_image.mpr ⟨e,inside,same⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem journey_charged_partners {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {owner : E → V} {R : V → ℕ} {S : Finset V} {w : E → ℝ} {u τ : ℝ} {s b t c : Finset E} {p : List (E × E)}
    (path : Journey owner R S w u s b τ t c p) : c.card≤b.card+p.length := by
  induction path with
  | stop _ => simp
  | @ring u s b r w τ t c p _ _ _ _ _ ih =>
      have bound := card_insert_le w b
      simp only [List.length_cons]
      omega

/-- On every simple completion of the actual stopped history, at most one new
vertex per served partner can belong to the final closure. This charges
the terminal closure to the active prefix, excluding the later completion
of the matching. -/
theorem terminal_size_at_physical_stop {n : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V]
    (owner : Fin n → V) (R : V → ℕ) (S : Finset V) (k : ℕ) (even : n=2*k)
    (incident : ∃ e,owner e∈S) (rp : ∀ v,0<R v) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin n => lifetime),
      let p := activePrefix owner R S k ∅ (priorityList (Tuple.sort w))
      let f := pairMate (allPairs owner R S k w)
      ∀ (simple : SimpleEnds owner f) [DecidableRel (matchGraph owner f (output_is_pairing owner R S k even w).1 simple).Adj],
      (GTAll.closure (matchGraph owner f (output_is_pairing owner R S k even w).1 simple) R S).card≤S.card+p.length := by
  filter_upwards [physical_path owner R S k even incident] with w result
  obtain ⟨_,_,_,_,_,s,b,path,closed⟩ := result
  intro p f simple dec
  rw [←closed simple]
  have bound := journey_charged_partners path
  simp only [card_empty,zero_add] at bound
  exact (charged_vertices owner R S b rp).trans (Nat.add_le_add_left bound _)

end GTAll.Clocks
