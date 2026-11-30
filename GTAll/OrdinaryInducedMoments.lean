import GTAll.OrdinaryAllRootMoments
import GTAll.OrdinaryPhysicalVariance

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All ordinary power sums on the actual fixed threshold-one label set.
In particular j=3 and j=5 pay the fourth and sixth moment bounds needed
for the physical variances of S₂ and S₃. -/
theorem induced_power_moment_upper (N : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (sub : (Fintype.card (Ordinary R):ℝ)*μ.real {true}<1) (j : ℕ) (pos : 0<j) :
    let m := Fintype.card (Ordinary R)
    let δ := 1-(m:ℝ)*μ.real {true}
    (∫ b : Address N V → Bool,ordinaryPower ((graph b).induce {v | R v=1}) (j+1)
      ∂Measure.pi (fun _ : Address N V => μ))≤m*((j.factorial:ℝ)*(δ/2)/(δ^2/4)^j) := by
  let m := Fintype.card (Ordinary R)
  let P := Measure.pi (fun _ : Address m (Ordinary R) => μ)
  rw [induced_payoff_integral N m R μ (fun H => ordinaryPower H (j+1))]
  simp_rw [ordinary_power_roots]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact (sum_le_sum (fun u _ => original_root_power_upper m le_rfl u μ sub j pos)).trans_eq (by simp [nsmul_eq_mul,m])

/-- Fixed-label physical variances of all positive component powers have
the finite order m δ^{3-4k} for k≥1, obtained through true component
deletion and the original row exploration. -/
theorem induced_power_variance_upper (N : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (sub : (Fintype.card (Ordinary R):ℝ)*μ.real {true}<1) (k : ℕ) :
    let m := Fintype.card (Ordinary R)
    let δ := 1-(m:ℝ)*μ.real {true}
    let j := 2*k+1
    variance (fun b : Address N V → Bool => ordinaryPower ((graph b).induce {v | R v=1}) (k+1))
      (Measure.pi (fun _ : Address N V => μ))≤m*((j.factorial:ℝ)*(δ/2)/(δ^2/4)^j) := by
  let e : Ordinary R ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have var := embedded_component_variance N k e μ
  apply var.trans
  simpa only [show 2*(k+1)=2*k+1+1 by omega] using induced_power_moment_upper N R μ sub (2*k+1) (by omega)

end GTAll.Quenched
