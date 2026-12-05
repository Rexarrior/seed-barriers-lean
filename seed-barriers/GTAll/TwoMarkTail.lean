import GTAll.ClockEndpoints

namespace GTAll.Endpoints

open MeasureTheory GTAll.Marks
set_option autoImplicit false

theorem zero_one_probability (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    let p := μ.real {true}
    (binomLaw (Fin t) μ).real {k | k<2}=(1-p)^t+t*p*(1-p)^(t-1) := by
  let B := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure B := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have pair : {k : ℕ | k<2}=({0}:Set ℕ) ∪ {1} := by ext k; simp; omega
  have dis : Disjoint ({0}:Set ℕ) {1} := by simp
  have mass (j : ℕ) : B.real {j}=(t.choose j:ℝ)*(μ.real {true})^j*(1-μ.real {true})^(t-j) := by
    rw [measureReal_def,binomial_mass,Fintype.card_fin]
    simp [measureReal_def,ENNReal.toReal_sub_of_le (prob_le_one (μ:=μ) (s:={true})) ENNReal.one_ne_top]
  change B.real {k | k<2}=_
  rw [pair,measureReal_union dis (measurableSet_singleton _),mass,mass]
  simp

theorem fewer_two_bound (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) (ht : 0<t) :
    let p := μ.real {true}
    (binomLaw (Fin t) μ).real {k | k<2}≤(1+t*p)*Real.exp (-(((t:ℝ)-1)*p)) := by
  let p := μ.real {true}
  have non : 0≤p := measureReal_nonneg
  have top : p≤1 := (measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have h : 1-p≤Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  have powb (a : ℕ) : (1-p)^a≤Real.exp (-((a:ℝ)*p)) := by
    rw [show -((a:ℝ)*p)=(a:ℝ)*(-p) by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr top) h a
  have cast : ((t-1:ℕ):ℝ)=(t:ℝ)-1 := by rw [Nat.cast_sub ht,Nat.cast_one]
  have scale := powb (t-1)
  rw [cast] at scale
  have zero := (powb t).trans (Real.exp_le_exp.mpr (by nlinarith only [non] : -((t:ℝ)*p)≤ -(((t:ℝ)-1)*p)))
  rw [zero_one_probability]
  apply (add_le_add zero (mul_le_mul_of_nonneg_left scale (mul_nonneg (Nat.cast_nonneg _) non))).trans_eq
  ring

theorem er_fewer_two {β d n : ℝ} (b0 : 0<β) (b1 : β≤1) (dp : 0<d) (np : 0<n)
    (scale : 4≤β*n) (μ : Measure Bool) [IsProbabilityMeasure μ] (p : μ.real {true}=d/n) :
    (binomLaw (Fin ⌊β*n⌋₊) μ).real {k | k<2}≤(1+d)*Real.exp (-(β/2*d)) := by
  let t := ⌊β*n⌋₊
  have hi : (t:ℝ)≤β*n := Nat.floor_le (mul_nonneg b0.le np.le)
  have lo : β*n-1<(t:ℝ) := Nat.sub_one_lt_floor _
  have tp : 0<t := by exact_mod_cast (by linarith : (0:ℝ)<t)
  have eq : β*n*(d/n)=β*d := by field_simp; ring
  have top : t*(d/n)≤d := by
    have b := mul_le_mul_of_nonneg_right hi (div_nonneg dp.le np.le)
    rw [eq] at b; exact b.trans (mul_le_of_le_one_left dp.le b1)
  have low : β/2*d≤((t:ℝ)-1)*(d/n) := by
    have b := mul_le_mul_of_nonneg_right (by linarith : β*n/2≤(t:ℝ)-1) (div_nonneg dp.le np.le)
    convert b using 1; field_simp; ring
  have h := fewer_two_bound μ t tp
  dsimp only at h; rw [p] at h
  exact h.trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (neg_le_neg low)) (Real.exp_pos _).le (by positivity))

theorem degree_fewer_two {β d : ℝ} (b0 : 0<β) (b1 : β≤1) (large : 4≤d)
    (k : ℕ) (lo : d/2≤k) (hi : (k:ℝ)≤2*d) (μ : Measure Bool) [IsProbabilityMeasure μ] (p : μ.real {true}=β) :
    (binomLaw (Fin k) μ).real {j | j<2}≤2*(1+d)*Real.exp (-(β/4*d)) := by
  have kp : 0<k := by exact_mod_cast (by linarith : (0:ℝ)<k)
  have h := fewer_two_bound μ k kp
  dsimp only at h; rw [p] at h
  have a : 1+k*β≤2*(1+d) := by nlinarith only [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) k) b1,hi]
  have b : β/4*d≤((k:ℝ)-1)*β := by
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith : d/4≤(k:ℝ)-1) b0.le]
  exact h.trans (mul_le_mul a (Real.exp_le_exp.mpr (neg_le_neg b)) (Real.exp_pos _).le (by linarith))

end GTAll.Endpoints
