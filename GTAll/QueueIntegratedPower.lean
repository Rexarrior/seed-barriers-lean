import GTAll.OrdinaryInducedMoments
import GTAll.OrdinaryCountedPowers

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory GTAll.Marks
open Classical

/-- Integrating the actual fourth power sum (and any higher fixed power)
on any edge-dependent environment event inside the slack band. This pays the
unaveraged S₄ in the early profile, with a budget chosen after the environment. -/
theorem integrated_ordinary_band_power (n N j : ℕ) (nz : 0<n)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ]
    {d a : ℝ} (dp : 0<d) (ap : 0<a) (edge : μ.real {true}=d/n)
    (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool)))
    (inside : ∀ z∈A,a/d≤1-(Fintype.card (Ordinary z.1):ℝ)*μ.real {true}) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
    (∫ z in A,ordinaryPower ((graph z.2).induce {v | z.1 v=1}) (j+2) ∂P)≤
      ((j+1).factorial:ℝ)*4^(j+1)/(2*a^(2*j+1))*n*d^(2*j) := by
  let T := Measure.pi (fun _ : Fin n => ν)
  let Q := Measure.pi (fun _ : Address N (Fin n) => μ)
  let X (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := ordinaryPower ((graph z.2).induce {v | z.1 v=1}) (j+2)
  let C := ((j+1).factorial:ℝ)*4^(j+1)/(2*a^(2*j+1))*n*d^(2*j)
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have range (z) : X z∈Set.Icc 0 ((n:ℝ)^(j+2)) := by
    have h := ordinary_power_range ((graph z.2).induce {v | z.1 v=1}) (j+1)
    have le : Fintype.card (Ordinary z.1)≤n := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun v => z.1 v=1)
    exact ⟨h.1,h.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le) _)⟩
  have integrable : Integrable X (T.prod Q) := by
    apply (integrable_const (μ:=T.prod Q) ((n:ℝ)^(j+2))).mono' (measurable_of_countable X).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (range z).1]; exact (range z).2)
  have row (R : Fin n → ℕ) : (∫ y,A.indicator X (R,y) ∂Q)≤C := by
    by_cases witnesses : ∃ y,(R,y)∈A
    · obtain ⟨y,hy⟩ := witnesses
      have gap := inside (R,y) hy
      have sub : (Fintype.card (Ordinary R):ℝ)*μ.real {true}<1 := by linarith [(div_pos ap dp).trans_le gap]
      have size : (Fintype.card (Ordinary R):ℝ)≤n/d := by
        rw [edge,←mul_div_assoc,div_lt_one np] at sub
        exact (le_div_iff₀ dp).mpr sub.le
      have bound := count_moment_scale j dp ap np.le size gap (induced_power_moment_upper N R μ sub (j+1) (by omega))
      exact (integral_mono (μ:=Q) Integrable.of_finite Integrable.of_finite
        (fun y => Set.indicator_le_self' (fun z _ => (range z).1) (R,y))).trans bound
    · have zero (y) : A.indicator X (R,y)=0 := Set.indicator_of_not_mem (fun h => witnesses ⟨y,h⟩) _
      simp only [zero,integral_zero]
      dsimp [C]; positivity
  change (∫ z in A,X z ∂T.prod Q)≤C
  rw [←integral_indicator MeasurableSet.of_discrete,integral_prod _ (integrable.indicator MeasurableSet.of_discrete)]
  exact (integral_mono (integrable.indicator MeasurableSet.of_discrete).integral_prod_left (integrable_const C) row).trans_eq (by simp)

end GTAll.Quenched
