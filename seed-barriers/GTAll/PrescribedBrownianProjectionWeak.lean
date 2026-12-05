import GTAll.PrescribedBrownianFiniteCharacteristic
import GTAll.ReferenceFilteredWeakLimit

namespace GTAll.Prescribed
open MeasureTheory Filter Topology Finset Real GTAll.Clocks GTAll.ERCenter
open scoped BoundedContinuousFunction

/-- Every scalar projection of the ordinary field on the original clocks
converges in law to its centered normal, including projections with zero
variance. All sampling times and coefficients are fixed before the limit. -/
theorem physical_brownian_projection_weak (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) → ∀ (I : Type) [Fintype I] (t m : I → ℝ), (∀ i,0≤t i) →
    let V := ∑ i,∑ k,(m i*m k)*min (t i) (t k)
    0≤V ∧ ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ z,f ((d n*a n)⁻¹*(∑ i,m i*ordinaryField (j n) (S n) (ν n) (t i*u n) z))
        ∂Measure.pi (fun i => clockRowLaw (j n i) (ν n))) atTop
        (𝓝 (∫ x,f x ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal V))) := by
  classical
  intro A a u X cap I inst t m tn V
  let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  let F n i := ordinaryField (j n) (S n) (ν n) (t i*u n)
  let Y n (z : ∀ i,(Fin (j n i) → ℝ) × ℕ) := (d n*a n)⁻¹*(∑ i,m i*F n i z)
  have field n i : MemLp (F n i) 2 (P n) := by
    unfold F ordinaryField
    apply memLp_finset_sum
    intro v _
    by_cases hit : v∈S n
    · simp only [hit,if_true]; exact memLp_const 0
    · simp only [hit,if_false]
      have loss : MemLp (ordinaryLoss (j n v) (t i*u n)) 2 (clockRowLaw (j n v) (ν n)) := by
        apply MemLp.of_bound (ordinary_loss_measurable _ _).aestronglyMeasurable (j n v:ℝ)
        exact .of_forall (fun w => by unfold ordinaryLoss; split <;> simp)
      exact (loss.sub (memLp_const _)).comp_measurePreserving
        (coordinate_law (fun v => clockRowLaw (j n v) (ν n)) v)
  have lp (n : ℕ) : MemLp (Y n) 2 (P n) :=
    (memLp_finset_sum _ (fun i _ => (field n i).const_mul (m i))).const_mul _
  let μ (n : ℕ) : ProbabilityMeasure ℝ := ⟨(P n).map (Y n),isProbabilityMeasure_map (lp n).1.aemeasurable⟩
  have sqmeas : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
  have mom (n : ℕ) : (∫ x : ℝ,x^2 ∂(μ n : Measure ℝ))=(∫ z,(∑ i,m i*F n i z)^2 ∂P n)/(d n*a n)^2 := by
    change (∫ x : ℝ,x^2 ∂(P n).map (Y n))=_
    rw [integral_map (lp n).1.aemeasurable sqmeas.aestronglyMeasurable]
    simp only [Y,mul_pow,integral_const_mul,inv_pow,div_eq_mul_inv]
    rw [mul_comm]
  have variance := physical_brownian_finite_linear_variance c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap I t m tn
  have lim : Tendsto (fun n => ∫ x : ℝ,x^2 ∂(μ n : Measure ℝ)) atTop (𝓝 V) :=
    variance.congr fun n => (mom n).symm
  have vn : 0≤V := ge_of_tendsto' lim (fun n => integral_nonneg (fun x : ℝ => sq_nonneg x))
  refine ⟨vn,?_⟩
  let γ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 (Real.toNNReal V),inferInstance⟩
  have chars (s : ℝ) : Tendsto (fun n => charFun (μ n : Measure ℝ) s) atTop (𝓝 (charFun (γ : Measure ℝ) s)) := by
    have cf := physical_brownian_finite_characteristic c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms
      X cap I t (fun i => s*m i) tn
    have cov : (∑ i,∑ k,(s*m i*(s*m k))*min (t i) (t k))=V*s^2 := by
      simp only [V,sum_mul]; apply sum_congr rfl; intro i _
      exact sum_congr rfl (fun k _ => by ring)
    rw [cov] at cf
    have γcf : charFun (γ : Measure ℝ) s=Complex.exp (-((V*s^2:ℝ):ℂ)/2) := by
      change charFun (ProbabilityTheory.gaussianReal 0 (Real.toNNReal V)) s=_
      rw [ProbabilityTheory.charFun_gaussianReal]
      push_cast
      simp [Real.coe_toNNReal _ vn,neg_div]
    rw [γcf]
    apply cf.congr
    intro n
    change _=charFun ((P n).map (Y n)) s
    rw [charFun_apply_real,integral_map (lp n).1.aemeasurable
      (show Continuous (fun x : ℝ => Complex.exp ((s:ℂ)*x*Complex.I)) from
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable]
    apply integral_congr_ae
    refine .of_forall (fun z => ?_)
    have scaled : (∑ i,s*m i*F n i z)=s*(∑ i,m i*F n i z) := by simp only [mul_sum,mul_assoc]
    change Complex.exp (((((d n*a n)⁻¹*(∑ i,s*m i*F n i z)):ℝ):ℂ)*Complex.I)=_
    rw [scaled]
    simp only [Y,Complex.ofReal_mul]; congr 1; ring
  have moment : ∀ᶠ n in atTop,Integrable (fun x : ℝ => x^2) (μ n : Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(μ n : Measure ℝ))≤V+1 := by
    filter_upwards [lim.eventually (gt_mem_nhds (lt_add_one V))] with n bound
    exact ⟨(integrable_map_measure sqmeas.aestronglyMeasurable (lp n).1.aemeasurable).mpr
      ((memLp_two_iff_integrable_sq (lp n).1).mp (lp n)),bound.le⟩
  have weak := GTAll.GaussianLimit.filtered_weak_limit_of_bounded_moments atTop μ γ chars (V+1) (by linarith) moment
  intro f
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak f).congr
  intro n
  exact integral_map (lp n).1.aemeasurable f.continuous.aestronglyMeasurable
end GTAll.Prescribed
