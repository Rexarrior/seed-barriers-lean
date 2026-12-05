import GTAll.EnumerationReduction
import GTAll.PairingOutput
import GTAll.RaceTrace

namespace GTAll.Enumeration

open MeasureTheory GTAll.Pairing GTAll.Clocks GTAll.ClockQueue GTAll.GraphPorts Finset
variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- An entire uniform-pairing class in the hypothesis of the enumeration lemma:
    degree at most one, with any number of isolated vertices. Every completion
    is simple and the full logarithmic formula holds exactly at every size. -/
theorem degree_one_exact [Nonempty (Fin n)] (d : V → ℕ) (idx : Fin n ≃ (Σ i,Fin (d i))) (cap : ∀ i,d i≤1)
    (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) :
    let owner := fun e : Fin n => (idx e).1
    let P := (clockProduct n).real {time | SimpleEnds owner (pairMate (allPairs owner R seed k time))}
    let m₂ := ∑ i,((d i).descFactorial 2:ℝ)
    P=1 ∧ m₂=0 ∧ Real.log P= -(m₂/n)/2-(m₂/n)^2/4 := by
  let owner := fun e : Fin n => (idx e).1
  have injective : Function.Injective owner := by
    intro x y eq
    have count : Fintype.card (Port owner (owner x))≤1 := (ports_count idx (owner x)).le.trans (cap _)
    let a : Port owner (owner x) := ⟨x,rfl⟩
    let b : Port owner (owner x) := ⟨y,eq.symm⟩
    exact congrArg Subtype.val ((Fintype.card_le_one_iff.mp count) a b)
  have all (time) : SimpleEnds owner (pairMate (allPairs owner R seed k time)) := by
    let m := (output_is_pairing owner R seed k even time).1
    exact ⟨fun x eq => m.moves x (mem_univ x) (injective eq).symm,fun {_ _} eq _ => injective eq⟩
  have univ : {time | SimpleEnds owner (pairMate (allPairs owner R seed k time))}=Set.univ :=
    Set.eq_univ_of_forall all
  have low (i) : (d i).descFactorial 2=0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by have := cap i; omega)
  dsimp only
  change (clockProduct n).real {time | SimpleEnds owner (pairMate (allPairs owner R seed k time))}=1 ∧ _
  have zero : (∑ i,((d i).descFactorial 2:ℝ))=0 := sum_eq_zero (fun i _ => by rw [low]; norm_num)
  rw [univ,measureReal_univ_eq_one,zero]; norm_num

end GTAll.Enumeration
