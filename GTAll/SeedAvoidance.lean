import GTAll.ClockMixture
import Mathlib.Data.Finset.Card

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks
open Classical

/-- Cross-product inequality for two disjoint forbidden sets in an exact
    sample without replacement. Also covers sizes at which a binomial
    coefficient is zero. -/
theorem choose_disjoint_avoid (n a b k : ℕ) (fit : a+b≤n) :
    (n-a-b).choose k*n.choose k ≤ (n-a).choose k*(n-b).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases fits : k+1≤n-a-b
    · let t := n-a-b-k
      have pad : n=t+k+a+b := by dsimp [t]; omega
      have left : (n-a-b-k)*(n-k) ≤ (n-a-k)*(n-b-k) := by
        have aa : n-a-b-k=t := rfl
        have bb : n-k=t+a+b := by omega
        have ab : n-a-k=t+b := by omega
        have ba : n-b-k=t+a := by omega
        rw [aa,bb,ab,ba]; nlinarith
      have prod := Nat.mul_le_mul ih left
      have side (u v : ℕ) : (u.choose (k+1)*v.choose (k+1))*((k+1)*(k+1)) =
          (u.choose k*v.choose k)*((u-k)*(v-k)) := by
        calc _ = (u.choose (k+1)*(k+1))*(v.choose (k+1)*(k+1)) := by ring
             _ = _ := by rw [Nat.choose_succ_right_eq,Nat.choose_succ_right_eq]; ring
      rw [←side,←side] at prod
      exact Nat.le_of_mul_le_mul_right prod (by positivity)
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge fits)]

variable {V : Type*} [Fintype V] [DecidableEq V]
local instance seedAvoidanceFinsetSpace : MeasurableSpace (Finset V) := ⊤
local instance seedAvoidanceFinsetDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

theorem seed_avoid_probability (k : ℕ) (hk : k≤Fintype.card V) (A : Finset V) :
    (seeds k hk).real {S | Disjoint S A} =
      (((Fintype.card V-A.card).choose k:ℕ):ℝ)/(Fintype.card V).choose k := by
  rw [measureReal_def,seeds,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast]
  have banned : {x∈seedOptions (V:=V) k | Disjoint x A} = (univ \ A).powersetCard k := by
    ext S
    simp only [mem_filter,seedOptions,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨hk',avoid⟩
      exact ⟨fun v hv => mem_sdiff.mpr ⟨mem_univ _,fun no => disjoint_left.mp avoid hv no⟩,hk'⟩
    · rintro ⟨sub,hk'⟩
      exact ⟨hk',disjoint_left.mpr (fun _ hv hA => (mem_sdiff.mp (sub hv)).2 hA)⟩
  congr 1
  · norm_cast
    calc
      _ = ((univ \ A).powersetCard k).card := by
        apply congrArg Finset.card
        rw [←banned]
        ext S
        simp
      _ = _ := by simp [card_sdiff (subset_univ A)]
  · simp [seedOptions]

theorem disjoint_seed_misses (k : ℕ) (hk : k≤Fintype.card V) (A B : Finset V) (off : Disjoint A B) :
    let μ := seeds k hk
    μ.real ({S | Disjoint S A} ∩ {S | Disjoint S B}) ≤ μ.real {S | Disjoint S A}*μ.real {S | Disjoint S B} := by
  have ev : ({S | Disjoint S A} ∩ {S | Disjoint S B} : Set (Finset V))={S | Disjoint S (A∪B)} := by ext S; simp
  have cards := card_union_of_disjoint off
  have enough : A.card+B.card≤Fintype.card V := cards ▸ card_le_univ (A∪B)
  have denominator : (0:ℝ)<(Fintype.card V).choose k := by exact_mod_cast Nat.choose_pos hk
  dsimp only
  rw [ev,seed_avoid_probability,seed_avoid_probability,seed_avoid_probability,cards,Nat.sub_add_eq]
  have prod := choose_disjoint_avoid (Fintype.card V) A.card B.card k enough
  rw [div_mul_div_comm,div_le_div_iff₀ denominator (mul_pos denominator denominator)]
  have lifted : (((Fintype.card V-A.card-B.card).choose k:ℕ):ℝ)*(Fintype.card V).choose k ≤
      (((Fintype.card V-A.card).choose k:ℕ):ℝ)*(Fintype.card V-B.card).choose k := by exact_mod_cast prod
  nlinarith only [mul_le_mul_of_nonneg_right lifted denominator.le]

end GTAll.Quenched
