import GTAll.PoissonGrid
import GTAll.ERMarkedVariance
import GTAll.TypedShortfall
namespace GTAll.ERFixedMargin
open GTAll.ERCenter GTAll.Marks GTAll.Rows GTAll.Endpoints Set MeasureTheory ProbabilityTheory
open Filter Topology Real

noncomputable def twoHitReward : ℕ → ℝ := (Ici 2).indicator (fun _ => 1)

theorem poisson_two_hit_exact (x : NNReal) :
    (poissonMeasure x).real (Ici 2)=1-(1+(x:ℝ))*exp (-(x:ℝ)) ∧
    response twoHitReward x=1-(1+(x:ℝ))*exp (-(x:ℝ)) := by
  let P := poissonMeasure x
  have atom (k : ℕ) : P.real {k}=poissonPMFReal x k := by
    rw [measureReal_def,show P=(poissonPMF x).toMeasure from rfl,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal poissonPMFReal_nonneg
  have compl : Ici (2:ℕ)=(({0}:Set ℕ)∪{1})ᶜ := by ext n;simp;omega
  have exactTail : P.real (Ici 2)=1-(1+(x:ℝ))*exp (-(x:ℝ)) := by
    rw [compl,measureReal_compl (by measurability),measureReal_univ_eq_one,
      measureReal_union (by simp) (measurableSet_singleton _),atom,atom]
    simp [poissonPMFReal];ring
  refine ⟨exactTail,?_⟩
  have hb (k) : |twoHitReward k|≤1 := by by_cases h : 2≤k <;> simp [twoHitReward,indicator_apply,h]
  rw [response_integral hb x]
  exact (integral_indicator_one measurableSet_Ici).trans exactTail

theorem leave_one_uniform_two_hit {d : ℕ → ℝ} {C x : ℝ} (xn : 0≤x) (dg : Tendsto d atTop atTop)
    (j : ∀ n,Fin n → ℕ) (deg : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n)) :
    ∀ η>0,∀ᶠ n : ℕ in atTop,∀ i : Fin n,∀ μ : Measure Bool,∀ _ : IsProbabilityMeasure μ,
      μ.real {true}=x/d n →
      |(binomLaw (Fin (j n i-1)) μ).real (Ici 2)-(1-(1+x)*exp (-x))|<η := by
  intro η ep
  have hg (k) : twoHitReward k∈Icc 0 1 := by by_cases h : 2≤k <;> simp [twoHitReward,indicator_apply,h]
  have hb k : |twoHitReward k|≤1 := by rw [abs_of_nonneg (hg k).1];exact (hg k).2
  have cont := Metric.continuousAt_iff.mp (response_deriv hb x).continuousAt (η/2) (half_pos ep)
  obtain ⟨u,up,close⟩ := cont
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have sg : Tendsto (fun n => sqrt (d n)) atTop atTop := by simpa only [sqrt_eq_rpow] using (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp dg
  have root := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp sg
  have adj := ((root.const_mul C).add inv).mul_const x
  have approx := inv.const_mul (2*x^2)
  simp only [mul_zero,add_zero,zero_mul,Function.comp_def] at adj approx
  filter_upwards [deg,dg.eventually (degree_band C),dg.eventually_ge_atTop x,
    adj.eventually (gt_mem_nhds up),approx.eventually (gt_mem_nhds (half_pos ep))] with n env band xd a b
  intro i μ inst prob
  let k := j n i-1
  have dp : 0<d n := by linarith only [band.1]
  have kp : 1≤j n i := by
    have h := (band.2 _ (env i)).1
    exact_mod_cast (show (1:ℝ)≤j n i by linarith only [h,band.1])
  have kr : (k:ℝ)=(j n i:ℝ)-1 := by dsimp only [k];rw [Nat.cast_sub kp,Nat.cast_one]
  have move : |(k:ℝ)-d n|≤C*sqrt (d n)+1 := by
    rw [kr,show (j n i:ℝ)-1-d n=((j n i:ℝ)-d n)-1 by ring]
    exact (abs_sub _ _).trans (by simpa using add_le_add_right (env i) 1)
  have sc : ((C*sqrt (d n)+1)/d n)*x=(C*(sqrt (d n))⁻¹+(d n)⁻¹)*x := by
    have sr := sq_sqrt dp.le
    have sp := sqrt_pos.2 dp
    field_simp [dp.ne',sp.ne'];linear_combination C*x*d n*sr
  have prox : |(k:ℝ)*(x/d n)-x|<u := by
    rw [show (k:ℝ)*(x/d n)-x=(((k:ℝ)-d n)/d n)*x by field_simp;ring,
      abs_mul,abs_div,abs_of_pos dp,abs_of_nonneg xn]
    exact ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right move dp.le) xn).trans_eq sc).trans_lt a
  have app := binomial_poisson (div_nonneg xn dp.le) ((div_le_one dp).mpr xd) k twoHitReward hg
  have kb : (k:ℝ)≤2*d n := by linarith only [kr,(band.2 _ (env i)).2]
  have err : (k:ℝ)*(x/d n)^2<η/2 := by
    apply (mul_le_mul_of_nonneg_right kb (sq_nonneg _)).trans_lt
    rwa [show 2*d n*(x/d n)^2=(2*x^2)*(d n)⁻¹ by field_simp;ring]
  have dist := close (show dist ((k:ℝ)*(x/d n)) x<u from prox)
  have val := (poisson_two_hit_exact ⟨x,xn⟩).2
  change response twoHitReward x=1-(1+x)*exp (-x) at val
  have measure : (binomLaw (Fin k) μ).real (Ici 2)=bin (x/d n) k twoHitReward := by
    rw [←integral_indicator_one measurableSet_Ici]
    simpa only [twoHitReward,prob,Fintype.card_fin] using binomial_integral (Fin k) μ twoHitReward
  rw [measure,←val]
  have tri := abs_sub_le (bin (x/d n) k twoHitReward) (response twoHitReward (k*(x/d n))) (response twoHitReward x)
  rw [Real.dist_eq] at dist
  linarith only [tri,dist,err,app]
end GTAll.ERFixedMargin
