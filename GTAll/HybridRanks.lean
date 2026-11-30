import GTAll.MarkArray
import GTAll.ComponentColumns

namespace GTAll.Quenched
open Finset GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

noncomputable def ordinaryMass (z : C → ℕ) (seeded : Finset C) (H : ℕ)
    (U : ∀ c,Bits (Fin H × Fin (z c))) (h : ℕ) : ℕ :=
  ∑ c,if c∈seeded ∨ columnTime H (z c) (U c)≤h then z c else 0

noncomputable def bornOutside (L seeds : Finset V) (threshold : V → ℕ) (n : ℕ)
    (J : V → Fin n → Bool) (r : ℕ) :=
  (L \ seeds).filter fun u => threshold u ≤ (univ.filter (fun i : Fin n => i.val<r ∧ J u i=true)).card

theorem ordinaryMass_mono (z : C → ℕ) (seeded : Finset C) (H : ℕ) (U : ∀ c,Bits (Fin H × Fin (z c))) :
    Monotone (ordinaryMass z seeded H U) := by
  intro r t rt; apply sum_le_sum; intro c _
  by_cases hit : c∈seeded ∨ columnTime H (z c) (U c)≤r
  · have next : c∈seeded ∨ columnTime H (z c) (U c)≤t := hit.imp_right (fun h => h.trans rt)
    simp [hit,next]
  · simp [hit]

omit [Fintype V] in
theorem bornOutside_mono (L seeds : Finset V) (threshold : V → ℕ) (n : ℕ) (J : V → Fin n → Bool) :
    Monotone (bornOutside L seeds threshold n J) := by
  intro r t rt u hu
  obtain ⟨member,q⟩ := mem_filter.mp hu
  apply mem_filter.mpr; refine ⟨member,q.trans (card_le_card ?_)⟩
  intro i old
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp old).2.1.trans_le rt),(mem_filter.mp old).2.2⟩

/-- The exact section-5 hybrid queue, including its seeded outside count
    and completed J-array with the rank jump caused by the entered mass. -/
noncomputable def hybridQueue (L seeds : Finset V) (threshold : V → ℕ) (z : C → ℕ) (seeded : Finset C)
    (n H : ℕ) (U : ∀ c,Bits (Fin H × Fin (z c))) (J : V → Fin n → Bool) (h : ℕ) : ℤ :=
  ((L∩seeds).card:ℤ)+(bornOutside L seeds threshold n J (h+ordinaryMass z seeded H U h)).card-h

omit [Fintype V] in
theorem hybrid_first_zero (L seeds : Finset V) (threshold : V → ℕ) (z : C → ℕ) (seeded : Finset C)
    (n H : ℕ) (U : ∀ c,Bits (Fin H × Fin (z c))) (J : V → Fin n → Bool) :
    let Q := hybridQueue L seeds threshold z seeded n H U J
    (∀ h,Q h-1≤Q (h+1)) ∧ ∃ σ≤L.card,Q σ=0 ∧ ∀ j<σ,0<Q j := by
  let Q := hybridQueue L seeds threshold z seeded n H U J
  have step h : Q h-1≤Q (h+1) := by
    have time := Nat.add_le_add (Nat.le_succ h) (ordinaryMass_mono z seeded H U (Nat.le_succ h))
    have sub := card_le_card (bornOutside_mono L seeds threshold n J time)
    simp only [Nat.succ_eq_add_one] at sub
    dsimp only [Q,hybridQueue]
    push_cast
    omega
  have start : 0≤Q 0 := by dsimp only [Q,hybridQueue]; simp only [Nat.cast_zero,sub_zero]; positivity
  have last : Q L.card≤0 := by
    have sub : bornOutside L seeds threshold n J (L.card+ordinaryMass z seeded H U L.card) ⊆ L \ seeds := filter_subset _ _
    have count := card_le_card sub
    have both := card_sdiff_add_card_inter L seeds
    dsimp only [Q,hybridQueue]; omega
  let P (i : ℕ) := Q i ≤ 0
  have ex : ∃ i,P i := ⟨_,last⟩
  let σ := Nat.find ex
  have hi : σ≤L.card := Nat.find_min' ex last
  have prior j (lt : j<σ) : 0<Q j := lt_of_not_ge (Nat.find_min ex lt)
  have nonpos : Q σ≤0 := Nat.find_spec ex
  refine ⟨step,σ,hi,?_,prior⟩
  change Q σ=0
  by_cases zero : σ=0
  · rw [zero] at nonpos ⊢; omega
  · obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero zero
    have prev := prior j (by omega)
    have down := step j
    rw [eq,Nat.succ_eq_add_one] at nonpos ⊢
    omega

end GTAll.Quenched
