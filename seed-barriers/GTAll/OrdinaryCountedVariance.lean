import GTAll.OrdinaryCountPowerLaw
import GTAll.OrdinaryInducedMoments

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact equality of component-power variances under conditioning only
on the number of ordinary vertices and on a fresh graph on Fin m. -/
theorem counted_variance_canonical (N m j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m}) :
    let P := Measure.pi (fun _ : V => ν)
    let Q := Measure.pi (fun _ : Address N V => μ)
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    variance (fun z => ordinaryPower ((graph z.2).induce {v | z.1 v=1}) (j+1))
      (cond (P.prod Q) (A ×ˢ Set.univ))=
      variance (fun y : Address m (Fin m) → Bool => ordinaryPower (graph y) (j+1)) (Measure.pi (fun _ => μ)) := by
  let M := (Fintype.card V:ℝ)^(j+1)
  let E := ∫ y : Address m (Fin m) → Bool,ordinaryPower (graph y) (j+1) ∂Measure.pi (fun _ => μ)
  have mean := counted_graph_power_payoff N m j ν μ happens id M (fun t m => by simpa only [id_eq,abs_of_nonneg m.1] using m.2)
  let f (t : ℝ) := (t-E)^2
  have bound (t : ℝ) (r : t∈Set.Icc 0 M) : |f t|≤(M+|E|)^2 := by
    change |(t-E)^2|≤(M+|E|)^2
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs (t-E)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add_right (by simpa only [abs_of_nonneg r.1] using r.2) _)
  have centered := counted_graph_power_payoff N m j ν μ happens f _ bound
  dsimp only
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable,variance_eq_integral (measurable_of_countable _).aemeasurable]
  simp only [id_eq] at mean
  rw [mean]
  exact centered

/-- Finite upper bounds of orders m δ⁻⁵ and m δ⁻⁹ for the count-conditioned
physical S₂ and S₃ variances respectively, together with all positive orders. -/
theorem counted_variance_moment_upper (N m k : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m})
    (sub : (m:ℝ)*μ.real {true}<1) :
    let P := Measure.pi (fun _ : V => ν)
    let Q := Measure.pi (fun _ : Address N V => μ)
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    let δ := 1-(m:ℝ)*μ.real {true}
    let j := 2*k+1
    variance (fun z => ordinaryPower ((graph z.2).induce {v | z.1 v=1}) (k+1))
      (cond (P.prod Q) (A ×ˢ Set.univ))≤m*((j.factorial:ℝ)*(δ/2)/(δ^2/4)^j) := by
  dsimp only
  rw [counted_variance_canonical N m k ν μ happens]
  have var := embedded_component_variance m k (Function.Embedding.refl (Fin m)) μ
  have graphEq (b : Address m (Fin m) → Bool) : embeddedOrdinary (Function.Embedding.refl _) b=graph b := rfl
  simp_rw [graphEq] at var
  apply var.trans
  have gap : (Fintype.card (Fin m):ℝ)*μ.real {true}<1 := by simpa using sub
  rw [show 2*(k+1)=2*k+1+1 by omega]
  simp_rw [ordinary_power_roots]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact (sum_le_sum (fun u _ => original_root_power_upper m (by simp) u μ gap (2*k+1) (by omega))).trans_eq
    (by simp [nsmul_eq_mul])

end GTAll.Quenched
