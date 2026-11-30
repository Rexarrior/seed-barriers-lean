import GTAll.OrdinaryRootExponential
import GTAll.CountMomentTransfer

namespace GTAll.Quenched
open Finset MeasureTheory Real GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exp_pays_power (x : ℝ) (hx : 0≤x) (j : ℕ) (pos : 0<j) :
    x^j≤(j.factorial:ℝ)*(exp x-1) := by
  have sub : ({0,j} : Finset ℕ)⊆range (j+1) := by
    intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl <;> simp
  have two := (sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => x^i/(i.factorial:ℝ)) sub
    (fun _ _ _ => by positivity)).trans (Real.sum_le_exp_of_nonneg hx (j+1))
  have ne : (0:ℕ)≠j := Nat.ne_of_lt pos
  simp only [sum_insert (show (0:ℕ)∉({j}:Finset ℕ) by simpa using ne),sum_singleton,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one] at two
  have paid : x^j/(j.factorial:ℝ)≤exp x-1 := by linarith
  have bound := (div_le_iff₀ (by positivity : (0:ℝ)<j.factorial)).mp paid
  simpa only [mul_comm] using bound

/-- All positive root moments on the original subcritical graph, of exact
order upper bound δ^{1-2j}, with explicit uniform finite constants. -/
theorem original_root_power_upper (n : ℕ) (room : Fintype.card V≤n) (v : V) (μ : Measure Bool)
    [IsProbabilityMeasure μ] (sub : (Fintype.card V:ℝ)*μ.real {true}<1) (j : ℕ) (pos : 0<j) :
    let δ := 1-(Fintype.card V:ℝ)*μ.real {true}
    (∫ b : Address n V → Bool,(ordinaryRootSize (graph b) v:ℝ)^j
      ∂Measure.pi (fun _ : Address n V => μ))≤(j.factorial:ℝ)*(δ/2)/(δ^2/4)^j := by
  let δ := 1-(Fintype.card V:ℝ)*μ.real {true}
  let θ := δ^2/4
  let P := Measure.pi (fun _ : Address n V => μ)
  let X (b : Address n V → Bool) : ℝ := ordinaryRootSize (graph b) v
  have dp : 0<δ := sub_pos.mpr sub
  have ep : 0<θ := by dsimp [θ]; positivity
  have moment := original_root_exponential n room v μ sub
  change (∫ b,exp (θ*X b) ∂P)≤1+δ/2 at moment
  have point (b : Address n V → Bool) : θ^j*(X b)^j≤(j.factorial:ℝ)*(exp (θ*X b)-1) := by
    rw [←mul_pow]
    exact exp_pays_power _ (mul_nonneg ep.le (Nat.cast_nonneg _)) j pos
  have paid := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite point
  rw [integral_const_mul,integral_const_mul,integral_sub Integrable.of_finite Integrable.of_finite] at paid
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at paid
  apply (le_div_iff₀ (pow_pos ep j)).mpr
  rw [mul_comm]
  exact paid.trans (mul_le_mul_of_nonneg_left (by linarith only [moment]) (Nat.cast_nonneg _))

end GTAll.Quenched
