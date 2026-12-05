import GTAll.ERThreeFourThresholdContrast
import GTAll.WindowResidualChernoff
namespace GTAll.ERCenter
open Set Finset MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks
open Classical

/-- For the manuscript's actual three atoms at 1, 2 and floor(2d/5),
the queue crossing probability at floor(n/4) is at most q₁+q₂+2e^(-d/100).
The estimate is uniform in n and applies in particular to d=(log n)^2. -/
theorem inaccessible_quarter_response (n : ℕ) (hn : 0<n) {d u v : ℝ} (large : 20≤d)
    (un : 0≤u) (vn : 0≤v) (room : u+v≤1)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (edge : μ.real {true}=d/n) :
    let t := n/4
    let h := ⌊2*d/5⌋₊
    let ν := residualThresholdLaw h u v
    bin (μ.real {true}) t (thresholdCDF ν)≤u+v+2*exp (-d/100) := by
  intro t h ν
  let D := binomLaw (Fin t) μ
  let p := μ.real {true}
  let e := d/10
  haveI : IsProbabilityMeasure ν := residual_threshold_measure_probability h un vn room
  haveI : IsProbabilityMeasure D := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<d := by linarith only [large]
  have pn : 0≤p := measureReal_nonneg
  have pu : p≤1 := measureReal_le_one
  have ep : 0<e := by dsimp [e]; positivity
  have nt : 4*(t:ℝ)≤n := by exact_mod_cast (show 4*t≤n by dsimp [t]; omega)
  have avg : (t:ℝ)*p≤d/4 := by
    dsimp only [p]; rw [edge,←mul_div_assoc]
    apply (div_le_iff₀ np).mpr
    nlinarith only [mul_le_mul_of_nonneg_right nt dp.le]
  have hh := Nat.lt_floor_add_one (2*d/5)
  have gap : (t:ℝ)*p+e≤(h:ℝ) := by dsimp only [e,h]; linarith only [hh,large,avg]
  have tw : 2<h := by dsimp only [h]; exact lt_of_lt_of_le (by decide : 2<3) (Nat.le_floor (by linarith only [large] : (3:ℝ)≤2*d/5))
  let H := {j : ℕ | j<h}
  have mass : ν.real H=u+v := by
    have o : 1∈H := by change 1<h; omega
    have s : 2∈H := tw
    have no : h∉H := by change ¬h<h;exact lt_irrefl _
    have zero : Measure.dirac h H=0 := by simp [Measure.dirac_apply' _ MeasurableSet.of_discrete,no]
    simp only [ν,residualThresholdLaw,measureReal_def,Measure.add_apply,Measure.smul_apply,
      Measure.dirac_apply_of_mem o,Measure.dirac_apply_of_mem s,
      zero,smul_eq_mul,mul_one,mul_zero,add_zero,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal un,
      ENNReal.toReal_ofReal vn]
  let B := {j : ℕ | e≤|(j:ℝ)-(t:ℝ)*p|}
  have inc : {z : ℕ × ℕ | z.1≤z.2}⊆H ×ˢ (Set.univ : Set ℕ) ∪ (Set.univ : Set ℕ) ×ˢ B := by
    intro z hz
    by_cases small : z.1<h
    · exact Or.inl ⟨small,trivial⟩
    · have hj : (h:ℝ)≤z.2 := by exact_mod_cast (le_of_not_gt small).trans hz
      exact Or.inr ⟨trivial,(show e≤(z.2:ℝ)-t*p by linarith only [gap,hj]).trans (le_abs_self _)⟩
  have tbd : D.real B≤2*exp (-(e^2)/(2*((t:ℝ)*p*(1-p)+e/3))) := by
    simpa only [D,B,p,Fintype.card_fin] using binomial_count_tail (Fin t) μ ep
  let den := 2*((t:ℝ)*p*(1-p)+e/3)
  have rest : 0≤1-p := sub_nonneg.mpr pu
  have pos : 0<den := by dsimp only [den]; positivity
  have bound : den≤d := by
    have vv := mul_le_mul_of_nonneg_left (show 1-p≤1 by linarith only [pn]) (mul_nonneg (Nat.cast_nonneg t) pn)
    dsimp only [den,e]; linarith only [vv,avg,dp]
  have ex : -(e^2)/den≤ -d/100 := by
    apply (div_le_iff₀ pos).mpr
    dsimp only [e]
    nlinarith only [mul_le_mul_of_nonneg_left bound dp.le]
  rw [←threshold_crossing_real t ν μ,measureReal_def,threshold_binomial_parameter]
  change (ν.prod D).real {z : ℕ × ℕ | z.1≤z.2}≤_
  apply (measureReal_mono inc).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod,measureReal_prod_prod,measureReal_univ_eq_one,measureReal_univ_eq_one,
    one_mul,mul_one,mass]
  exact add_le_add_left (tbd.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) (by norm_num))) _
end GTAll.ERCenter
