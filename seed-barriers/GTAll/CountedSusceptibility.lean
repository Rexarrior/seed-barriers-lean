import GTAll.OrdinaryPowerSums

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical

private theorem power_range {W : Type*} [Fintype W] (G : SimpleGraph W) (k : ℕ) :
    ordinaryPower G (k+1)∈Set.Icc 0 ((Fintype.card W:ℝ)^(k+1)) := by
  rw [ordinary_power_roots]
  constructor
  · exact sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
  · have size (u : W) : (ordinaryRootSize G u:ℝ)≤(Fintype.card W:ℝ) := by
      exact_mod_cast (Finset.card_le_univ (univ.filter (fun v => G.Reachable u v)))
    exact (sum_le_sum (s:=(univ : Finset W)) (fun u _ => pow_le_pow_left₀
      (Nat.cast_nonneg _) (size u) k)).trans_eq (by simp [nsmul_eq_mul,pow_succ'])

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under conditioning on the *number* of ordinary vertices on the joint
    original graph, the absolute susceptibility error is at most 2/δ⁴.
    The upper third power estimate is uniform on the same count atom. -/
theorem counted_susceptibility (N m : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m})
    (subcrit : (m:ℝ)*μ.real {true}<1) :
    let P := (Measure.pi (fun _ : V => ν)).prod (Measure.pi (fun _ : Address N V => μ))
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    let E (k) := ∫ z,ordinaryPower ((graph z.2).induce {v | z.1 v=1}) k ∂cond P (A ×ˢ Set.univ)
    let δ := 1-(m:ℝ)*μ.real {true}
    (m:ℝ)/δ-E 2∈Set.Icc 0 (2/δ^4) ∧ E 3≤2*m/δ^3 := by
  let P := Measure.pi (fun _ : V => ν)
  let Q := Measure.pi (fun _ : Address N V => μ)
  let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
  let δ := 1-(m:ℝ)*μ.real {true}
  let f (k : ℕ) (z : (V → ℕ) × (Address N V → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) k
  have range (k : ℕ) (z) : f (k+1) z∈Set.Icc 0 ((Fintype.card V:ℝ)^(k+1)) := by
    have h := power_range ((graph z.2).induce {v | z.1 v=1}) k
    have size : (Fintype.card (Ordinary z.1):ℝ)≤(Fintype.card V:ℝ) := by
      exact_mod_cast Fintype.card_subtype_le (fun v => z.1 v=1)
    exact ⟨h.1,h.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) size _)⟩
  have integ (k : ℕ) : Integrable (f (k+1)) (P.prod Q) := by
    apply (integrable_const (μ:=P.prod Q) ((Fintype.card V:ℝ)^(k+1))).mono'
      (measurable_of_countable _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (range k z).1]; exact (range k z).2)
  have per (R : V → ℕ) (hR : R∈A) := by
    have eq : Fintype.card (Ordinary R)=m := hR
    have gap : Fintype.card (Ordinary R)*μ.real {true}<1 := by simpa only [eq] using subcrit
    have estimate := frozen_susceptibility_sums N R μ gap
    dsimp only at estimate
    rw [eq] at estimate
    exact estimate
  have bounds := product_atom_interval P Q A MeasurableSet.of_discrete happens (f 2) (integ 1)
    (lo:=(m:ℝ)/δ-2/δ^4) (hi:=(m:ℝ)/δ) (fun R hR => by
      have h := (per R hR).1
      change (m:ℝ)/δ-(∫ y,f 2 (R,y) ∂Q)∈Set.Icc 0 (2/δ^4) at h
      exact ⟨by linarith [h.2],by linarith [h.1]⟩)
  have third := product_atom_interval P Q A MeasurableSet.of_discrete happens (f 3) (integ 2)
    (lo:=0) (hi:=2*m/δ^3) (fun R hR => ⟨integral_nonneg (fun y => (range 2 (R,y)).1),(per R hR).2⟩)
  change (m:ℝ)/δ-(∫ z,f 2 z ∂cond (P.prod Q) (A ×ˢ Set.univ))∈Set.Icc 0 (2/δ^4) ∧ _
  exact ⟨⟨by linarith [bounds.2],by linarith [bounds.1]⟩,third.2⟩

end GTAll.Quenched
