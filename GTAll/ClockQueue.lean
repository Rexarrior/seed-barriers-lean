import GTAll.ClockMatching

namespace GTAll.ClockQueue

open Finset

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def row (owner : E → V) (B : Finset E) (i : V) := B.filter (fun e => owner e=i)

def active (owner : E → V) (R : V → ℕ) (seed : Finset V) (expired : Finset E) :=
  seed ∪ univ.filter (fun i => R i≤(row owner expired i).card)

def inactive (owner : E → V) (R : V → ℕ) (seed : Finset V) (expired : Finset E) :=
  ∑ i,if i∉seed ∧ (row owner expired i).card<R i then
    (row owner univ i).card-(row owner expired i).card else 0

/-- Before activation, every removed end at a vertex has rung; no inactive
    end can have been chosen as a manual reservation. Every available inactive end
    has an unexpired clock, even if the current active reservation has already rung. -/
structure Invariant (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (expired remaining : Finset E) : Prop where
  future : ∀ e∈remaining,owner e∉active owner R seed expired → e∉expired
  removed : ∀ e,e∉remaining → e∉expired → owner e∈active owner R seed expired

omit [DecidableEq E] in
theorem initial (owner : E → V) (R : V → ℕ) (seed : Finset V) :
    Invariant owner R seed ∅ univ := ⟨by simp,by simp⟩

omit [Fintype E] [DecidableEq E] in
theorem active_mono (owner : E → V) (R : V → ℕ) (seed : Finset V) :
    Monotone (active owner R seed) := by
  intro b c h i hi
  rcases mem_union.mp hi with hs|hr
  · exact mem_union_left _ hs
  · apply mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    exact (mem_filter.mp hr).2.trans (card_le_card (filter_subset_filter _ h))

/-- The original-clock formula for H counts exactly the inactive unpaired ends. -/
theorem inactive_card (owner : E → V) (R : V → ℕ) (seed : Finset V)
    {b s : Finset E} (inv : Invariant owner R seed b s) :
    inactive owner R seed b=(s.filter (fun e => owner e∉active owner R seed b)).card := by
  let A := active owner R seed b
  have unexpired (i : V) (hi : i∉A) : row owner s i=row owner univ i \ row owner b i := by
    ext e
    simp only [row,mem_filter,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro ⟨hs,own⟩
      exact ⟨own,fun h => inv.future e hs (own ▸ hi) h.1⟩
    · rintro ⟨own,no⟩
      refine ⟨?_,own⟩
      by_contra gone
      exact hi (own ▸ inv.removed e gone (fun h => no ⟨h,own⟩))
  have inside (i : V) : row owner b i⊆row owner univ i := filter_subset_filter _ (subset_univ _)
  have total := sum_card_fiberwise_eq_card_filter s (univ \ A) owner
  unfold inactive
  rw [←show (s.filter (fun e => owner e∈univ \ A)).card=(s.filter (fun e => owner e∉A)).card by simp]
  rw [←total,←sum_filter]
  apply sum_congr _ _
  · ext i; simp [A,active,not_or,not_le]
  · intro i hi
    have no : i∉A := by simpa [A,active,not_or,not_le] using hi
    rw [←card_sdiff (inside i),←unexpired i no]
    rfl

/-- The fictitious last reservation produces the signed final value even when
    the last pair used all remaining ends. -/
theorem queue_sign (owner : E → V) (R : V → ℕ) (seed : Finset V)
    {b s : Finset E} (inv : Invariant owner R seed b s) :
    let W := (s.card:ℤ)-1
    let Q := W-(inactive owner R seed b:ℤ)
    (Q≥0 ↔ ∃ e∈s,owner e∈active owner R seed b) ∧
    (Q= -1 ↔ ∀ e∈s,owner e∉active owner R seed b) := by
  dsimp only
  rw [inactive_card owner R seed inv]
  have total := filter_card_add_filter_neg_card_eq_card (s:=s) (fun e => owner e∈active owner R seed b)
  have positive_iff :=  card_pos (s:=s.filter (fun e => owner e∈active owner R seed b))
  simp only [Finset.Nonempty,mem_filter] at positive_iff
  constructor
  · rw [show (∃ e∈s,owner e∈active owner R seed b) ↔ 0<(s.filter (fun e => owner e∈active owner R seed b)).card by simpa [exists_prop] using positive_iff.symm]; omega
  · constructor
    · intro h e he ha
      have pos := card_pos.mpr (show (s.filter (fun e => owner e∈active owner R seed b)).Nonempty from
        ⟨e,mem_filter.mpr ⟨he,ha⟩⟩)
      omega
    · intro h
      have zero : (s.filter (fun e => owner e∈active owner R seed b)).card=0 := by
        simp [filter_eq_empty_iff.mpr h]
      omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem reserve_count_drop (s : Finset E) {r w : E} (hr : r∈s) (hw : w∈s.erase r) :
    (((s.erase r).erase w).card:ℤ)-1=((s.card:ℤ)-1)-2 := by
  have first := card_erase_add_one hr
  have second := card_erase_add_one hw
  omega

end GTAll.ClockQueue
