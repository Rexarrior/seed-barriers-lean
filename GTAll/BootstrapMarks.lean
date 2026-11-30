import GTAll.MatchingGraph

namespace GTAll.ClockQueue

open Finset GTAll.Pairing

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- The path actually exposed from a fixed full pairing. b stores the received
    partner marks, including marks at already active vertices. -/
inductive Reach (owner : E → V) (R : V → ℕ) (seed : Finset V) (f : E → E) :
    Finset E → Finset E → Prop
  | start : Reach owner R seed f univ ∅
  | expose {s b r} : Reach owner R seed f s b → r∈s → owner r∈active owner R seed b →
      Reach owner R seed f ((s.erase r).erase (f r)) (insert (f r) b)

theorem remaining_closed (owner : E → V) (R : V → ℕ) (seed : Finset V) (f : E → E)
    (mate : Mate univ f) {s b : Finset E} (p : Reach owner R seed f s b) : Mate s f := by
  induction p with
  | start => exact mate
  | expose _ hr _ ih => exact mate_remove ih hr

theorem removed_or_marked (owner : E → V) (R : V → ℕ) (seed : Finset V) (f : E → E)
    {s b : Finset E} (p : Reach owner R seed f s b) :
    ∀ e,e∉s → e∉b → owner e∈active owner R seed b := by
  induction p with
  | start => simp
  | @expose s b r _ hr ha ih =>
    intro e gone unmarked
    have no := not_or.mp (fun h => unmarked (mem_insert.mpr h))
    apply active_mono owner R seed (subset_insert _ _)
    by_cases eq : e=r
    · exact eq ▸ ha
    · exact ih e (fun h => gone (mem_erase.mpr ⟨no.1,mem_erase.mpr ⟨eq,h⟩⟩)) no.2

theorem licensed (owner : E → V) (R : V → ℕ) (seed : Finset V) (f : E → E)
    (mate : Mate univ f) (simple : GTAll.Clocks.SimpleEnds owner f)
    [DecidableRel (matchGraph owner f mate simple).Adj] {s b : Finset E} (p : Reach owner R seed f s b) :
    let C := GTAll.closure (matchGraph owner f mate simple) R seed
    (∀ e∈b,owner (f e)∈C) ∧ active owner R seed b⊆C := by
  let G := matchGraph owner f mate simple
  let C := GTAll.closure G R seed
  have enter (b : Finset E) (ok : ∀ e∈b,owner (f e)∈C) : active owner R seed b⊆C := by
    intro i hi
    rcases mem_union.mp hi with hs|h
    · exact (GTAll.closure_least G R seed).1 hs
    have hits := (mem_filter.mp h).2
    have small : row owner b i ⊆ univ.filter (fun e => owner e=i ∧ owner (f e)∈C) := by
      intro e he
      obtain ⟨hb,own⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_univ _,own,ok _ hb⟩
    have bound := hits.trans (card_le_card small)
    rw [←active_neighbors owner f mate simple C i] at bound
    have : i∈GTAll.step G R C := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bound⟩)
    simpa only [C,GTAll.closure_fixed] using this
  induction p with
  | start => exact ⟨by simp,enter _ (by simp)⟩
  | @expose s b r _ hr ha ih =>
    have ok : ∀ e∈insert (f r) b,owner (f e)∈C := by
      intro e he
      rcases mem_insert.mp he with rfl|old
      · rw [mate.reverse _ (mem_univ _)]; exact ih.2 ha
      · exact ih.1 _ old
    exact ⟨ok,enter _ ok⟩

/-- Every reachable terminal state on a simple completed graph has exactly the
    least bootstrap closure, regardless of the legal reservation choices. -/
theorem terminal_closure (owner : E → V) (R : V → ℕ) (seed : Finset V) (f : E → E)
    (mate : Mate univ f) (simple : GTAll.Clocks.SimpleEnds owner f)
    [DecidableRel (matchGraph owner f mate simple).Adj] {s b : Finset E}
    (p : Reach owner R seed f s b) (stop : ∀ e∈s,owner e∉active owner R seed b) :
    active owner R seed b=GTAll.closure (matchGraph owner f mate simple) R seed := by
  let A := active owner R seed b
  let G := matchGraph owner f mate simple
  have cs := GTAll.closure_least G R seed
  apply Subset.antisymm (licensed owner R seed f mate simple p).2
  apply cs.2.2 A subset_union_left
  apply Subset.antisymm _ (GTAll.subset_step G R A)
  intro i hi
  rcases mem_union.mp hi with old|h
  · exact old
  by_contra inactive
  have inc : univ.filter (fun e => owner e=i ∧ owner (f e)∈A)⊆row owner b i := by
    intro e he
    obtain ⟨own,neighbor⟩ := (mem_filter.mp he).2
    have gone : e∉s := fun hs => stop _ ((remaining_closed owner R seed f mate p).stays _ hs) neighbor
    exact mem_filter.mpr ⟨by
      by_contra no
      exact inactive (own ▸ removed_or_marked owner R seed f p e gone no),own⟩
  have bound := (mem_filter.mp h).2
  change R i≤(G.neighborFinset i ∩ A).card at bound
  rw [active_neighbors owner f mate simple A i] at bound
  exact inactive (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bound.trans (card_le_card inc)⟩))

end GTAll.ClockQueue
