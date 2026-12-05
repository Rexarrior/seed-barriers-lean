import GTAll.OrdinaryBusyMoment
import GTAll.BernsteinProduct

namespace GTAll.Quenched
open Finset MeasureTheory Real
open Classical
variable {V : Type*} [Fintype V]

def offspring (x : V → Bool) := (univ.filter (fun v => x v=true)).card

/-- The original m Bernoulli trials in a padded service row pay the queue
exponential step at θ=δ²/4 and u=log(1+δ/2), δ=1-mp. -/
theorem ordinary_exponential_step (μ : Measure Bool) [IsProbabilityMeasure μ]
    (subcrit : (Fintype.card V:ℝ)*μ.real {true}<1) :
    let δ := 1-(Fintype.card V:ℝ)*μ.real {true}
    let u := log (1+δ/2)
    exp (δ^2/4)*(∫ x : V → Bool,exp (u*offspring x) ∂Measure.pi (fun _ : V => μ))≤exp u := by
  let p := μ.real {true}
  let m : ℝ := Fintype.card V
  let δ := 1-m*p
  let s := δ/2
  let u := log (1+s)
  have dp : 0<δ := sub_pos.mpr subcrit
  have sn : 0≤s := by dsimp [s]; positivity
  have one : 0<1+s := by linarith
  let B := ({true} : Set Bool).indicator (fun _ => (1:ℝ))
  let F (b : Bool) := 1+s*B b
  have on (b : Bool) : F b=(if b=true then exp u else 1) := by
    cases b <;> simp [F,B,Set.indicator_apply,u,exp_log one]
  have mB : (∫ b,B b ∂μ)=p := by rw [show B=({true} : Set Bool).indicator (fun _ => (1:ℝ)) from rfl,
    integral_indicator (measurableSet_singleton _),setIntegral_const]; simp [p]
  have mF : (∫ b,F b ∂μ)=1+s*p := by
    simp only [F]; rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,mB,integral_const,measureReal_univ_eq_one,one_smul]
  have prod (x : V → Bool) : exp (u*offspring x)=∏ v,F (x v) := by
    simp only [on,←Finset.prod_filter,prod_const,←Real.exp_nat_mul]
    unfold offspring; congr 1; ring
  letI : MeasureSpace Bool := ⟨μ⟩
  haveI : SigmaFinite (volume : Measure Bool) := by change SigmaFinite μ; infer_instance
  have mgf : (∫ x : V → Bool,exp (u*offspring x) ∂Measure.pi (fun _ : V => μ))=(1+s*p)^(Fintype.card V) := by
    simp_rw [prod]
    calc _ = ∏ _v : V,∫ b,F b ∂μ := integral_fintype_prod_eq_prod V (fun _ => F)
         _ = _ := by simp only [mF,prod_const,card_univ]
  have single : 1+s*p≤exp (s*p) := by linarith [Real.add_one_le_exp (s*p)]
  have pn : 0≤p := measureReal_nonneg
  have power := pow_le_pow_left₀ (show 0≤1+s*p by positivity) single (Fintype.card V)
  rw [←Real.exp_nat_mul] at power
  have logBound : s-s^2≤u := by
    apply le_trans _ (one_sub_inv_le_log_of_pos one)
    have bound : (s-s^2)*(1+s)≤s := by nlinarith only [mul_nonneg sn (sq_nonneg s)]
    have id : 1-(1+s)⁻¹=s/(1+s) := by field_simp
    rw [id]; exact (le_div_iff₀ one).mpr bound
  have price : δ^2/4+m*(s*p)≤u := by
    have rel : m*p=1-δ := by dsimp [δ]; ring
    calc _ = δ^2/4+s*(1-δ) := by rw [←rel]; ring
         _ = s-s^2 := by dsimp [s]; ring
         _ ≤ _ := logBound
  change exp (δ^2/4)*_≤exp u
  rw [mgf]
  exact (mul_le_mul_of_nonneg_left power (exp_pos _).le).trans ((exp_add _ _).symm.le.trans (exp_le_exp.mpr price))

end GTAll.Quenched
