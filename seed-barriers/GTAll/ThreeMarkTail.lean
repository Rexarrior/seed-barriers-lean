import GTAll.TypedShortfall
import Mathlib.Data.Nat.Choose.Cast

namespace GTAll.Endpoints
open MeasureTheory GTAll.Marks
set_option autoImplicit false

theorem fewer_three_bound (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) (ht : 2≤t) :
    let p := μ.real {true}
    (binomLaw (Fin t) μ).real {k | k<3}≤(1+t*p+(t*p)^2/2)*Real.exp (-(((t:ℝ)-2)*p)) := by
  let p := μ.real {true}
  let B := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure B := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have non : 0≤p := measureReal_nonneg
  have top : p≤1 := (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have partition : {k : ℕ | k<3}={k : ℕ | k<2} ∪ {2} := by ext k; simp; omega
  have dj : Disjoint {k : ℕ | k<2} {2} := by simp
  have a := fewer_two_bound μ t (by omega)
  change B.real {k | k<2}≤(1+t*p)*Real.exp (-(((t:ℝ)-1)*p)) at a
  have b : B.real {2}=(t.choose 2:ℝ)*p^2*(1-p)^(t-2) := by
    rw [measureReal_def,binomial_mass,Fintype.card_fin]
    simp [p,measureReal_def,ENNReal.toReal_sub_of_le (prob_le_one (μ:=μ) (s:={true})) ENNReal.one_ne_top]
  have powb (j : ℕ) : (1-p)^j≤Real.exp (-((j:ℝ)*p)) := by
    rw [show -((j:ℝ)*p)=(j:ℝ)*(-p) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr top) (by linarith only [Real.add_one_le_exp (-p)]) j
  have h := powb (t-2)
  rw [Nat.cast_sub ht,Nat.cast_ofNat] at h
  have factor : (t.choose 2:ℝ)*p^2≤(t*p)^2/2 := by
    rw [Nat.cast_choose_two]; nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg p)]
  let e := Real.exp (-(((t:ℝ)-2)*p))
  have small : Real.exp (-(((t:ℝ)-1)*p))≤e := Real.exp_le_exp.mpr (by nlinarith only [non])
  change B.real {k | k<3}≤(1+t*p+(t*p)^2/2)*e
  rw [partition,measureReal_union dj (measurableSet_singleton _),b,add_mul]
  exact add_le_add (a.trans (mul_le_mul_of_nonneg_left small (by positivity)))
    (mul_le_mul factor h (pow_nonneg (sub_nonneg.mpr top) _) (by positivity))

theorem er_fewer_three {β d n : ℝ} (b0 : 0<β) (b1 : β≤1) (d1 : 1≤d) (np : 0<n)
    (scale : 6≤β*n) (μ : Measure Bool) [IsProbabilityMeasure μ] (prob : μ.real {true}=d/n) :
    (binomLaw (Fin ⌊β*n⌋₊) μ).real {j | j<3}≤2*(1+d^2)*Real.exp (-(β/2*d)) := by
  let t := ⌊β*n⌋₊
  have dp : 0<d := by linarith
  have hi : (t:ℝ)≤β*n := Nat.floor_le (mul_nonneg b0.le np.le)
  have lo : β*n-1<(t:ℝ) := Nat.sub_one_lt_floor _
  have two : 2≤t := by exact_mod_cast (by linarith : (2:ℝ)≤t)
  have eq : β*n*(d/n)=β*d := by field_simp; ring
  have top : t*(d/n)≤d := by
    have z := mul_le_mul_of_nonneg_right hi (div_nonneg dp.le np.le)
    rw [eq] at z; exact z.trans (mul_le_of_le_one_left dp.le b1)
  have low : β/2*d≤((t:ℝ)-2)*(d/n) := by
    have z := mul_le_mul_of_nonneg_right (by linarith : β*n/2≤(t:ℝ)-2) (div_nonneg dp.le np.le)
    convert z using 1; field_simp; ring
  have h := fewer_three_bound μ t two; dsimp only at h; rw [prob] at h
  apply h.trans
  exact mul_le_mul (by nlinarith only [top,sq_le_sq' ((neg_nonpos.mpr dp.le).trans (mul_nonneg (Nat.cast_nonneg _) (div_nonneg dp.le np.le)) : -d≤t*(d/n)) top,sq_nonneg (d-1)])
    (Real.exp_le_exp.mpr (neg_le_neg low)) (Real.exp_pos _).le (by positivity)

theorem degree_fewer_three {β d : ℝ} (b0 : 0<β) (b1 : β≤1) (large : 8≤d)
    (k : ℕ) (lo : d/2≤k) (hi : (k:ℝ)≤2*d) (μ : Measure Bool) [IsProbabilityMeasure μ] (p : μ.real {true}=β) :
    (binomLaw (Fin k) μ).real {j | j<3}≤4*(1+d^2)*Real.exp (-(β/4*d)) := by
  have k2 : 2≤k := by exact_mod_cast (by linarith : (2:ℝ)≤k)
  have dp : 0<d := by linarith
  have h := fewer_three_bound μ k k2; dsimp only at h; rw [p] at h
  have top := (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) k) b1).trans hi
  have sq := sq_le_sq' (by nlinarith only [dp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) b0.le] : -(2*d)≤k*β) top
  have low : β/4*d≤((k:ℝ)-2)*β := by nlinarith only [mul_le_mul_of_nonneg_right (by linarith : d/4≤(k:ℝ)-2) b0.le]
  exact h.trans (mul_le_mul (by nlinarith only [top,sq,sq_nonneg (d-1)])
    (Real.exp_le_exp.mpr (neg_le_neg low)) (Real.exp_pos _).le (by positivity))
end GTAll.Endpoints
