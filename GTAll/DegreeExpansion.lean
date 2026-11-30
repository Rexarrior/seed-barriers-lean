import GTAll.TypedCoefficients
import GTAll.TypedShortfall

namespace GTAll.TypedMargin
open Filter Finset Set MeasureTheory GTAll.ERCenter GTAll.Prescribed
set_option autoImplicit false

variable {V : Type*} [Fintype V] [Nonempty V]

theorem regular_coefficients (k : ℕ) (large : 1≤k) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (pos : ν.real {0}=0) {c : ℝ} (one : ν.real {1}=(1-c/k)/k) :
    let degree := fun _ : V => k
    let g := fun _ : V => thresholdCDF ν
    typedB degree k g=(c+1)/k-c/(k:ℝ)^2 ∧
    typedK degree k g=(ν.real {2}-ν.real {1})*((k:ℝ)-1)*((k:ℝ)-2) := by
  have kp : (0:ℝ)<k := by exact_mod_cast large
  have N : (0:ℝ)<Fintype.card V := by positivity
  dsimp only
  have data := atom_data ν pos
  simp only [typedB,typedK,weight]
  rw [data.2.2.1,data.2.1,one]
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.descFactorial_one,Nat.cast_descFactorial_two,
    Nat.cast_sub large,Nat.cast_one]
  constructor <;> field_simp <;> ring

theorem third_factorial_expansion (C : ℝ) :
    ∀ᶠ d : ℝ in atTop,∀ (n : ℕ) (_ : 0<n) (degree : Fin n → ℕ),
      mean (fun i => (degree i:ℝ))=d → (∀ i,|(degree i:ℝ)-d|≤C*Real.sqrt d) →
      |mean (fun i => ((degree i).descFactorial 3:ℝ))/d-d^2|≤(5+4*C^2)*d := by
  filter_upwards [GTAll.Endpoints.degree_band C] with d band
  intro n hn degree avg envelope
  have dp : 0<d := by linarith [band.1]
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have ds : 1≤d := by linarith [band.1]
  have totals : (∑ i,(degree i:ℝ))=n*d := by
    simp only [mean,Fintype.card_fin] at avg
    field_simp at avg; linarith only [avg]
  let y := fun i => (degree i:ℝ)-d
  let a := 3*d^2-6*d+2
  let e := (5+4*C^2)*d^2
  have centered : ∑ i,y i=0 := by dsimp [y]; rw [sum_sub_distrib,totals]; simp
  have point (i : Fin n) : |((degree i).descFactorial 3:ℝ)-d^3-a*y i|≤e := by
    have band' := band.2 _ (envelope i)
    have ki : 2≤degree i := by exact_mod_cast (show (2:ℝ)≤degree i by linarith [band.1,band'.1])
    have fac : ((degree i).descFactorial 3:ℝ)=(degree i:ℝ)*((degree i:ℝ)-1)*((degree i:ℝ)-2) := by
      simp [Nat.descFactorial_succ,Nat.cast_sub ki,Nat.cast_sub (Nat.le_trans (by decide : 1≤2) ki)]; ring
    have absY : |y i|≤d := abs_le.mpr ⟨by dsimp [y]; linarith [band'.1],by dsimp [y]; linarith [band'.2]⟩
    have sqY := pow_le_pow_left₀ (abs_nonneg _) (envelope i) 2
    change |y i|^2≤(C*Real.sqrt d)^2 at sqY
    rw [sq_abs,mul_pow,Real.sq_sqrt dp.le] at sqY
    have err : ((degree i).descFactorial 3:ℝ)-d^3-a*y i=
        -3*d^2+2*d+(3*d-3)*(y i)^2+(y i)^3 := by rw [fac]; dsimp [a,y]; ring
    rw [err]; apply abs_le.mpr
    have cubic : |(y i)^3|≤C^2*d*d := by
      rw [pow_succ _ 2,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul sqY absY (abs_nonneg _) (mul_nonneg (sq_nonneg _) dp.le)
    have quad := mul_le_mul_of_nonneg_left sqY (by linarith : 0≤3*d-3)
    have q0 : 0≤(3*d-3)*(y i)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    dsimp [e]
    constructor <;> nlinarith only [(abs_le.mp cubic).1,(abs_le.mp cubic).2,quad,q0,
      mul_nonneg (sq_nonneg C) dp.le,mul_nonneg dp.le (sub_nonneg.mpr ds),dp,sq_nonneg C,sq_nonneg d]
  have err := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i (_ : i∈Finset.univ) => point i))
  simp only [sum_sub_distrib,←mul_sum,centered,mul_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at err
  have res := div_le_div_of_nonneg_right err (mul_pos np dp).le
  unfold mean
  dsimp only [e] at res
  rw [Fintype.card_fin]
  convert res using 1
  · rw [←abs_of_pos (mul_pos np dp),←abs_div]; congr 1; field_simp; ring
  · field_simp; ring

end GTAll.TypedMargin
