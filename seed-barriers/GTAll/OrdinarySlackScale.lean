import GTAll.OrdinaryCountBand

namespace GTAll.Quenched
open Finset MeasureTheory
open Classical

/-- Uniform probability bound at the exact stochastic scale of the
    threshold-count slack, with all probabilities under the original law. -/
theorem ordinary_slack_scale (n : ℕ) (np : 0<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {c d t : ℝ} (cn : 0≤c) (dp : 0<d) (tp : 0<t) (law : ν.real {1}=(1-c/d)/d) :
    let P := Measure.pi (fun _ : Fin n => ν)
    let M (R : Fin n → ℕ) := (univ.filter (fun i => R i=1)).card
    P.real {R | t*Real.sqrt (d^3/n)≤|d*(1-(M R:ℝ)*(d/n))-c|}≤1/t^2 := by
  let P := Measure.pi (fun _ : Fin n => ν)
  let M (R : Fin n → ℕ) := (univ.filter (fun i => R i=1)).card
  let X (R : Fin n → ℕ) := d*(1-(M R:ℝ)*(d/n))-c
  let v := d^3/(n:ℝ)
  let q := ν.real {1}
  have rn : 0<(n:ℝ) := by exact_mod_cast np
  have vp : 0<v := by dsimp [v]; positivity
  have qp : 0≤q := measureReal_nonneg
  have small : q≤1/d := by dsimp [q]; rw [law]; gcongr; linarith [div_nonneg cn dp.le]
  have val := threshold_count_slack n np ν dp law
  change (∫ R,(X R)^2 ∂P)=d^4/n*q*(1-q) at val
  have moment : (∫ R,(X R)^2 ∂P)≤v := by
    rw [val]
    calc
      _ ≤ d^4/n*q*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ d^4/n*(1/d) := by rw [mul_one]; gcongr
      _ = v := by dsimp [v]; field_simp; ring
  have bounded : Integrable (fun R => (X R)^2) P := by
    let g (i : Fin (n+1)) : ℝ := (d*(1-(i.val:ℝ)*(d/n))-c)^2
    let k (R : Fin n → ℕ) : Fin (n+1) := ⟨M R, Nat.lt_succ_of_le (by
      simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_filter_le (s:=(univ : Finset (Fin n))) (p:=fun i => R i=1))⟩
    exact (Integrable.of_finite (μ:=P.map k) (f:=g)).comp_measurable (measurable_of_countable k)
  have scale : (t*Real.sqrt v)^2=t^2*v := by rw [mul_pow,Real.sq_sqrt vp.le]
  have sets : {R | t*Real.sqrt v≤|X R|}={R | t^2*v≤(X R)^2} := by
    ext R; simp only [Set.mem_setOf_eq]
    rw [←scale,←sq_abs (X R)]
    exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).symm
  have tail := (mul_meas_ge_le_integral_of_nonneg (μ:=P)
    (Filter.Eventually.of_forall (fun R => sq_nonneg (X R))) bounded (t^2*v)).trans moment
  change P.real {R | t*Real.sqrt v≤|X R|}≤1/t^2
  rw [sets,le_div_iff₀ (sq_pos_of_pos tp)]
  apply (mul_le_mul_right vp).mp
  simpa only [one_mul,mul_one,mul_assoc,mul_comm,mul_left_comm] using tail

end GTAll.Quenched
