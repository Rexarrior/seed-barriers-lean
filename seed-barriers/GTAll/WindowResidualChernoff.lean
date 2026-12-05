import GTAll.WindowResidualCounts

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real Set GTAll.Rows GTAll.Marks

/-- The tail budget on R and the binomial lower tail are charged before
restricting to any activation event. -/
theorem residual_tail_split (t : ℕ) (v e : ℝ) (ep : 0<e)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (gap : v+e≤(t:ℝ)*μ.real {true}) :
    let p := μ.real {true}
    (ν.prod (binomLaw (Fin t) μ)).real {z | z.2<z.1}≤ν.real {r | v<(r:ℝ)}+
      2*exp (-(e^2)/(2*((t:ℝ)*p*(1-p)+e/3))) := by
  intro p
  let D := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure D := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let A := {r : ℕ | v<(r:ℝ)}
  let B := {j : ℕ | e≤|(j:ℝ)-t*p|}
  have inc : {z : ℕ × ℕ | z.2<z.1} ⊆ A ×ˢ (Set.univ : Set ℕ) ∪ (Set.univ : Set ℕ) ×ˢ B := by
    intro z hz
    by_cases big : v<(z.1:ℝ)
    · exact Or.inl ⟨big,trivial⟩
    · apply Or.inr
      refine ⟨trivial,?_⟩
      change e≤|(z.2:ℝ)-t*p|
      apply le_trans _ (neg_le_abs _)
      have lt : (z.2:ℝ)<z.1 := by exact_mod_cast (show z.2<z.1 from hz)
      change e≤ -((z.2:ℝ)-t*p)
      linarith only [gap,lt,le_of_not_gt big]
  have bd := binomial_count_tail (Fin t) μ ep
  apply (measureReal_mono (μ:=ν.prod D) inc).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod,measureReal_prod_prod,measureReal_univ_eq_one,measureReal_univ_eq_one,mul_one,one_mul]
  exact add_le_add_left (by simpa only [Fintype.card_fin] using bd) _

/-- The exponent depends only on ρ and κ. The finite floor error costs
at most one expected mark because p=d/n≤1. -/
theorem original_window_residual_chernoff {ρ κ : ℝ} (rp : 0<ρ) (rk : ρ<κ) :
    ∃ b>0,∀ᶠ d : ℝ in atTop,∀ n : ℕ,0<n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    μ.real {true}=d/n →
      (ν.prod (binomLaw (Fin ⌊κ*n⌋₊) μ)).real {z | z.2<z.1}≤ν.real {r | ρ*d<(r:ℝ)}+exp (-(b*d)) := by
  let a := (κ-ρ)/2
  let b := a^2/(4*(κ+a/3))
  have ap : 0<a := half_pos (sub_pos.mpr rk)
  have kp := rp.trans rk
  have bp : 0<b := by dsimp only [b]; positivity
  refine ⟨b,bp,?_⟩
  filter_upwards [eventually_ge_atTop (1/a),eventually_ge_atTop (log 2/b)] with d d1 d2
  intro n nz ν μ _ _ rate
  have dp := (one_div_pos.mpr ap).trans_le d1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  let p := μ.real {true}
  let t := ⌊κ*n⌋₊
  have pp : 0<p := by change 0<μ.real {true}; rw [rate]; exact div_pos dp np
  have p1 : p≤1 := measureReal_le_one
  have unit : (n:ℝ)*p=d := by change (n:ℝ)*μ.real {true}=_; rw [rate]; field_simp
  have hi : (t:ℝ)*p≤κ*d := (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg kp.le np.le)) pp.le).trans_eq (by rw [mul_assoc,unit])
  have lo := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (κ*(n:ℝ))).le pp.le
  have gap : ρ*d+a*d≤(t:ℝ)*p := by
    have one := (div_le_iff₀ ap).mp d1
    have m : κ*n*p=κ*d := by rw [mul_assoc,unit]
    change κ*n*p≤((t:ℝ)+1)*p at lo
    dsimp only [a] at one ⊢
    nlinarith only [lo,one,m,p1]
  have price := residual_tail_split t (ρ*d) (a*d) (mul_pos ap dp) ν μ gap
  apply price.trans (add_le_add_left _ _)
  have small : (t:ℝ)*p*(1-p)≤κ*d := (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) pp.le) (sub_le_self _ pp.le)).trans hi
  have nzp := sub_nonneg.mpr p1
  have den : 0<2*((t:ℝ)*p*(1-p)+a*d/3) := by positivity
  have bound : 2*b*d≤(a*d)^2/(2*((t:ℝ)*p*(1-p)+a*d/3)) := by
    apply (le_div_iff₀ den).mpr
    calc _ ≤ 2*b*d*(2*(κ*d+a*d/3)) := mul_le_mul_of_nonneg_left (by linarith only [small]) (by positivity)
         _ = _ := by dsimp only [b]; field_simp [show κ+a/3≠0 from (by positivity : 0<κ+a/3).ne']; ring
  have scale := (div_le_iff₀ bp).mp d2
  nth_rw 1 [←exp_log (by norm_num : (0:ℝ)<2)]
  rw [←exp_add]
  apply exp_le_exp.mpr
  change log 2+ -(a*d)^2/(2*((t:ℝ)*p*(1-p)+a*d/3))≤ -(b*d)
  linarith only [bound,scale,show -(a*d)^2/(2*((t:ℝ)*p*(1-p)+a*d/3))= -((a*d)^2/(2*((t:ℝ)*p*(1-p)+a*d/3))) by ring]

end GTAll.ERCenter
