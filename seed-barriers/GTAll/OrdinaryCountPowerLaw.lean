import GTAll.OrdinaryCanonicalPower
import GTAll.CountExpectation

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical

theorem ordinary_power_range {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    ordinaryPower G (j+1)∈Set.Icc 0 ((Fintype.card V:ℝ)^(j+1)) := by
  rw [ordinary_power_roots]
  constructor
  · exact sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
  · have size (u : V) : (ordinaryRootSize G u:ℝ)≤(Fintype.card V:ℝ) := by
      exact_mod_cast (Finset.card_le_univ (univ.filter (fun v => G.Reachable u v)))
    exact (sum_le_sum (s:=(univ : Finset V)) (fun u _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (size u) j)).trans_eq
      (by simp [nsmul_eq_mul,pow_succ'])

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conditional on the original threshold count, the power observable has
the complete law of the graph on Fin m, for all bounded scalar test functions
on the (finite) attainable range. -/
theorem counted_graph_power_payoff (N m j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m})
    (pay : ℝ → ℝ) (B : ℝ) (bounded : ∀ t∈Set.Icc 0 ((Fintype.card V:ℝ)^(j+1)),|pay t|≤B) :
    let P := Measure.pi (fun _ : V => ν)
    let Q := Measure.pi (fun _ : Address N V => μ)
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    (∫ z,pay (ordinaryPower ((graph z.2).induce {v | z.1 v=1}) (j+1)) ∂cond (P.prod Q) (A ×ˢ Set.univ))=
      ∫ y : Address m (Fin m) → Bool,pay (ordinaryPower (graph y) (j+1)) ∂Measure.pi (fun _ => μ) := by
  let P := Measure.pi (fun _ : V => ν)
  let Q := Measure.pi (fun _ : Address N V => μ)
  let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
  let f (z : (V → ℕ) × (Address N V → Bool)) := pay (ordinaryPower ((graph z.2).induce {v | z.1 v=1}) (j+1))
  let val := ∫ y : Address m (Fin m) → Bool,pay (ordinaryPower (graph y) (j+1)) ∂Measure.pi (fun _ => μ)
  have int : Integrable f (P.prod Q) := by
    apply (integrable_const (μ:=P.prod Q) B).mono' (measurable_of_countable _).aestronglyMeasurable
    refine Filter.Eventually.of_forall (fun z => ?_)
    have range := ordinary_power_range ((graph z.2).induce {v | z.1 v=1}) j
    have size : (Fintype.card (Ordinary z.1):ℝ)≤(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_subtype_le (fun v => z.1 v=1)
    apply bounded _ ⟨range.1,range.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) size _)⟩
  have result := product_atom_interval P Q A MeasurableSet.of_discrete happens f int (lo:=val) (hi:=val)
    (fun R h => by change (∫ y,pay (ordinaryPower ((graph y).induce {v | R v=1}) (j+1)) ∂Q)∈Set.Icc val val
                   rw [fixed_count_power_payoff N m j R h μ pay]; exact ⟨le_rfl,le_rfl⟩)
  exact le_antisymm result.2 result.1

end GTAll.Quenched
