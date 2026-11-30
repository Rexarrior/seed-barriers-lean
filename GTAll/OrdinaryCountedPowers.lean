import GTAll.OrdinaryCountPowerLaw
import GTAll.OrdinaryAllRootMoments

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete positive power moment bounds on the actual conditional count atom.
This includes any fixed exponent, with no upper bound on the threshold support. -/
theorem counted_power_moment_upper (N m j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ]
    (happens : 0<(Measure.pi (fun _ : V => ν)).real {R | Fintype.card (Ordinary R)=m})
    (sub : (m:ℝ)*μ.real {true}<1) (pos : 0<j) :
    let P := Measure.pi (fun _ : V => ν)
    let Q := Measure.pi (fun _ : Address N V => μ)
    let A := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    let δ := 1-(m:ℝ)*μ.real {true}
    (∫ z,ordinaryPower ((graph z.2).induce {v | z.1 v=1}) (j+1)
      ∂cond (P.prod Q) (A ×ˢ Set.univ))≤m*((j.factorial:ℝ)*(δ/2)/(δ^2/4)^j) := by
  let M := (Fintype.card V:ℝ)^(j+1)
  have law := counted_graph_power_payoff N m j ν μ happens id M
    (fun t ht => by simpa only [id_eq,abs_of_nonneg ht.1] using ht.2)
  simp only [id_eq] at law
  dsimp only
  rw [law]
  simp_rw [ordinary_power_roots]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have gap : (Fintype.card (Fin m):ℝ)*μ.real {true}<1 := by simpa using sub
  exact (sum_le_sum (fun u _ => original_root_power_upper m (by simp) u μ gap j pos)).trans_eq (by simp [nsmul_eq_mul])

/-- Exact rational conversion of the conditional moment constant for S_(j+2)
to the scale n*d^(2j) under the paper's lower δ bound and m≤n/d. -/
theorem count_moment_scale (j : ℕ) {m n d δ a E : ℝ} (dp : 0<d) (ap : 0<a)
    (nn : 0≤n) (size : m≤n/d) (gap : a/d≤δ)
    (mom : E≤m*((j+1).factorial*(δ/2)/(δ^2/4)^(j+1))) :
    E≤((j+1).factorial:ℝ)*4^(j+1)/(2*a^(2*j+1))*n*d^(2*j) := by
  have pos : 0<δ := (div_pos ap dp).trans_le gap
  have order : (a/d)^(2*j+1)≤δ^(2*j+1) := pow_le_pow_left₀ (div_nonneg ap.le dp.le) gap _
  let C := ((j+1).factorial:ℝ)*4^(j+1)/2
  have cn : 0≤C := by dsimp [C]; positivity
  have reduce : ((j+1).factorial:ℝ)*(δ/2)/(δ^2/4)^(j+1)=C/δ^(2*j+1) := by
    dsimp [C]
    rw [div_pow,←pow_mul]
    field_simp
    ring_nf
  have pay := div_le_div_of_nonneg_left cn (pow_pos (div_pos ap dp) _) order
  apply mom.trans
  rw [reduce]
  apply (mul_le_mul size pay (by positivity) (div_nonneg nn dp.le)).trans_eq
  dsimp [C]
  rw [div_pow,pow_succ (d:ℝ) (2*j)]
  field_simp
  ring

end GTAll.Quenched
