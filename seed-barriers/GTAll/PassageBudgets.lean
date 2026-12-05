import GTAll.DyadicEvents
import GTAll.LateMargins

namespace GTAll.ERFixedMargin
open Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.ERCenter GTAll.Rows

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
set_option autoImplicit false

theorem initial_probability (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d L r : ℝ}
    (d1 : 1≤d) (lp : 0<L) (rp : 0<r) (zero : thresholdCDF ν 0=0) (one : thresholdCDF ν 1≤1/d)
    (rate : μ.real {true}=d/(Fintype.card V:ℝ)) :
    let N := (Fintype.card V:ℝ)
    let E := {w : (V → ℕ) × Innovations m V | ∃ k≤cutoff L N d,r*N/d^4< |centeredCount S ν μ k w|}
    ((Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)).real E≤16*(L+L^2/2)/r^2*d^5/N := by
  let N := (Fintype.card V:ℝ)
  have Np : 0<N := by dsimp [N]; positivity
  have dp : 0<d := by linarith
  have H := (er_empirical_maximal (n:=m) S ν μ (cutoff L N d) (show 0<r*N/d^4 by positivity)).1
  have q := er_parameter_rank_bound ν μ dp Np zero one rate (cutoff L N d)
    (show (cutoff L N d:ℝ)≤N*(L/d^3) by convert (cutoff_bounds lp dp Np).1 using 1; ring)
  have eq : L/d^3+d^2*(L/d^3)^2/2=L/d^3+(L^2/2)/d^4 := by field_simp; ring
  rw [eq] at q
  have slack := div_le_div_of_nonneg_left (by positivity : 0≤L^2/2) (pow_pos dp 3)
    (pow_le_pow_right₀ d1 (show 3≤4 by decide))
  have rateQ : erParameter ν μ (cutoff L N d)≤(L+L^2/2)/d^3 := by linarith only [q,slack,add_div L (L^2/2) (d^3)]
  apply H.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rateQ (by positivity : 0≤16*N)) (sq_nonneg _)).trans_eq
  field_simp; ring

theorem late_probability (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {f : ℝ} (fp : 0<f) :
    let N := (Fintype.card V:ℝ)
    ((Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)).real
      {w | ∃ t,f*N/2< |centeredCount S ν μ t w|}≤32/f^2/N := by
  have Np : 0<(Fintype.card V:ℝ) := by positivity
  exact ((er_empirical_maximal (n:=m) S ν μ 0 (show 0<f*Fintype.card V/2 by positivity)).2).trans_eq (by field_simp; ring)

theorem budget_total {N d L r ρ f : ℝ} (np : 0<N) (d1 : 1≤d) (lp : 0<L) (pp : 0<ρ) (fp : 0<f) :
    16*(L+L^2/2)/r^2*d^5/N+32/ρ^2*((8/7)*d^5/(N*L^3)+(4/3)*d^4/(N*L^2))+32/f^2/N≤
      (16*(L+L^2/2)/r^2+32/ρ^2*((8/7)/L^3+(4/3)/L^2)+32/f^2)*d^5/N := by
  have dpos : 0<d := by linarith
  have a := pow_le_pow_right₀ d1 (show 4≤5 by decide)
  have b := one_le_pow₀ (n:=5) d1
  have mid := mul_le_mul_of_nonneg_left a (by positivity : 0≤32/ρ^2*(4/3)/(N*L^2))
  have late := mul_le_mul_of_nonneg_left b (by positivity : 0≤32/f^2/N)
  linear_combination mid+late

end GTAll.ERFixedMargin
