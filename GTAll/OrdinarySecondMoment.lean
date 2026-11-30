import GTAll.OrdinarySusceptibility
import GTAll.OrdinaryRootIdentity

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Physical upper side of the conditional second-power moment bound.
    Frozen threshold labels and arbitrary subcritical parameters. -/
theorem ordinary_second_moment_upper (n : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (subcritical : Fintype.card (Ordinary R)*μ.real {true}<1) :
    let G (x : Address n V → Bool) := (graph x).induce {v | R v=1}
    let m : ℝ := Fintype.card (Ordinary R)
    (∫ x,graphSecondPower (G x) ∂Measure.pi (fun _ : Address n V => μ))≤m/(1-m*μ.real {true}) := by
  let G (x : Address n V → Bool) := (graph x).induce {v | R v=1}
  let P := Measure.pi (fun _ : Address n V => μ)
  let root (u : Ordinary R) (x : Address n V → Bool) : ℝ := (univ.filter (fun v => (G x).Reachable u v)).card
  have decomp (x) : graphSecondPower (G x)=∑ u,root u x := graph_second_ordered_pairs (G x)
  change (∫ x,graphSecondPower (G x) ∂P)≤_
  simp_rw [decomp]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact (sum_le_sum (fun u _ => ordinary_root_susceptibility n R μ u subcritical)).trans_eq
    (by simp [div_eq_mul_inv,nsmul_eq_mul])

end GTAll.Quenched
