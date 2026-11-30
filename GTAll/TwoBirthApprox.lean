import GTAll.HitPolynomial
import GTAll.TwoMarkTail

namespace GTAll.Quenched
open MeasureTheory GTAll.Marks

noncomputable def twoBirth (p : ℝ) (m : ℕ) :=
  1-((1-p)^m+(m:ℝ)*p*(1-p)^(m-1))

/-- The analytic expression is the actual threshold-two row probability on
    the product space, including ranks zero and one. -/
theorem two_birth_law (μ : Measure Bool) [IsProbabilityMeasure μ] (m : ℕ) :
    (binomLaw (Fin m) μ).real {k : ℕ | 2≤k}=twoBirth (μ.real {true}) m := by
  let B := binomLaw (Fin m) μ
  letI : IsProbabilityMeasure B := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have eq : {k : ℕ | 2≤k}={k : ℕ | k<2}ᶜ := by ext k; simp
  change B.real _=_
  rw [eq,measureReal_compl (MeasurableSet.of_discrete)]
  simp only [measureReal_univ_eq_one]
  exact congrArg (fun a : ℝ => 1-a) (GTAll.Endpoints.zero_one_probability μ m)

private theorem two_birth_step (p : ℝ) (m : ℕ) :
    twoBirth p (m+2)-twoBirth p (m+1)=((m:ℝ)+1)*p^2*(1-p)^m := by
  simp only [twoBirth,show m+2-1=m+1 by omega,show m+1-1=m by omega,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  simp only [show m+2=m+1+1 by omega,pow_succ]
  ring

/-- Binomial pair mean minus the exact birth probability is between zero
    and twice the third binomial factorial moment. -/
theorem two_birth_remainder {p : ℝ} (hp : 0≤p) (top : p≤1) (m : ℕ) :
    let x : ℝ := m
    let err := x*(x-1)*p^2/2 - twoBirth p m
    0≤err ∧ err≤x*(x-1)*(x-2)*p^3/3 := by
  induction m with
  | zero => simp [twoBirth]
  | succ m ih =>
    cases m with
    | zero => simp [twoBirth]
    | succ m =>
      obtain ⟨base,rem⟩ := ih
      have step := two_birth_step p m
      have hit := (hit_polynomial hp top m).1
      have lower : 0≤1-(1-p)^m := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr top) (by linarith))
      have coef : 0≤((m:ℝ)+1)*p^2 := mul_nonneg (by positivity) (sq_nonneg p)
      have bottom := mul_nonneg coef lower
      have upper := mul_le_mul_of_nonneg_left hit coef
      dsimp only at base rem ⊢
      push_cast at base rem ⊢
      constructor <;> nlinarith only [base,rem,step,bottom,upper]

/-- At every rank the manuscript's polynomial replacement has this
    explicit uniform error, before the random total rank is substituted. -/
theorem two_birth_quadratic {p : ℝ} (hp : 0≤p) (top : p≤1) (m : ℕ) :
    |twoBirth p m-p^2*(m:ℝ)^2/2|≤(p*m)^3/3+p^2*m/2 := by
  obtain ⟨lo,hi⟩ := two_birth_remainder hp top m
  rw [abs_of_nonpos (by nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg p)] :
    twoBirth p m-p^2*(m:ℝ)^2/2≤0)]
  have polynomial : (m:ℝ)*((m:ℝ)-1)*((m:ℝ)-2)≤(m:ℝ)^3 := by
    cases m with
    | zero => norm_num
    | succ j => push_cast; nlinarith [sq_nonneg (j:ℝ),(Nat.cast_nonneg j : 0≤(j:ℝ))]
  nlinarith only [hi,mul_le_mul_of_nonneg_right polynomial (pow_nonneg hp 3)]

end GTAll.Quenched
