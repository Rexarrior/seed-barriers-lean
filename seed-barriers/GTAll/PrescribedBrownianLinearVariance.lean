import GTAll.PrescribedBrownianCrossLimit
import GTAll.PrescribedWindowPhysicalFieldOrigin

namespace GTAll.Prescribed
open MeasureTheory Filter Topology Finset Real GTAll.Clocks GTAll.ERCenter
set_option maxHeartbeats 500000

private theorem field_mem_two {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (t : ℝ) : MemLp (ordinaryField j S ν t) 2 (Measure.pi (fun i => clockRowLaw (j i) ν)) := by
  unfold ordinaryField
  apply memLp_finset_sum
  intro i _
  by_cases hit : i∈S
  · simp only [hit,if_true]; exact memLp_const 0
  · simp only [hit,if_false]
    have loss : MemLp (ordinaryLoss (j i) t) 2 (clockRowLaw (j i) ν) := by
      apply MemLp.of_bound (ordinary_loss_measurable _ _).aestronglyMeasurable (j i:ℝ)
      exact .of_forall (fun w => by unfold ordinaryLoss; split <;> simp)
    exact (loss.sub (memLp_const (ordinaryMean (j i) ν t))).comp_measurePreserving
      (coordinate_law (fun i => clockRowLaw (j i) ν) i)

private theorem linear_second_moment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω)
    (F : I → Ω → ℝ) (m : I → ℝ) (lp : ∀ i,MemLp (F i) 2 P) :
    (∫ z,(∑ i,m i*F i z)^2 ∂P)=∑ i,∑ j,(m i*m j)*(∫ z,F i z*F j z ∂P) := by
  have int (i j) : Integrable (fun z => (m i*m j)*(F i z*F j z)) P := ((lp i).integrable_mul (lp j)).const_mul (m i*m j)
  have eq (z) : (∑ i,m i*F i z)^2=∑ i,∑ j,(m i*m j)*(F i z*F j z) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => int i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => int i j)]
  simp only [integral_const_mul]

/-- All finite-dimensional linear projections of the original centered
ordinary field have their Brownian limiting variance. Times are arbitrary
nonnegative real numbers and need not be ordered or distinct. -/
theorem physical_brownian_finite_linear_variance (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (S : ∀ n,Finset (Fin n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n) → ∀ (I : Type) [Fintype I] (times coeff : I → ℝ), (∀ i,0≤times i) →
      Tendsto (fun n => (∫ z,(∑ i,coeff i*ordinaryField (j n) (S n) (ν n) (times i*u n) z)^2
        ∂Measure.pi (fun i => clockRowLaw (j n i) (ν n)))/(d n*a n)^2) atTop
        (𝓝 (∑ i,∑ k,(coeff i*coeff k)*min (times i) (times k))) := by
  intro A a u X cap I inst times coeff positive
  let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  let F n i := ordinaryField (j n) (S n) (ν n) (times i*u n)
  have pair (i k : I) : Tendsto (fun n => (∫ z,F n i z*F n k z ∂P n)/(d n*a n)^2)
      atTop (𝓝 (min (times i) (times k))) := by
    by_cases zi : times i=0
    · rw [zi,min_eq_left (positive k)]
      apply (tendsto_const_nhds (x:=(0:ℝ))).congr
      intro n
      have z : (∫ x,F n i x*F n k x ∂P n)=0 := by
        apply (integral_congr_ae ?_).trans (integral_zero _ _)
        filter_upwards [centered_fields_zero (j n) (ν n)] with x hx
        simp only [F,zi,zero_mul,(hx (S n)).1]
      rw [z,zero_div]
    by_cases zk : times k=0
    · rw [zk,min_eq_right (positive i)]
      apply (tendsto_const_nhds (x:=(0:ℝ))).congr
      intro n
      have z : (∫ x,F n i x*F n k x ∂P n)=0 := by
        apply (integral_congr_ae ?_).trans (integral_zero _ _)
        filter_upwards [centered_fields_zero (j n) (ν n)] with x hx
        simp only [F,zk,zero_mul,(hx (S n)).1,mul_zero]
      rw [z,zero_div]
    rcases le_total (times i) (times k) with ik|ki
    · rw [min_eq_left ik]
      exact physical_brownian_cross_limit c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap _ (lt_of_le_of_ne (positive i) (Ne.symm zi)) _ ik
    · rw [min_eq_right ki]
      have s := physical_brownian_cross_limit c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap _ (lt_of_le_of_ne (positive k) (Ne.symm zk)) _ ki
      exact s.congr (fun n => congrArg (fun a : ℝ => a/(d n*brownianSeedUnit n (A n))^2)
        (integral_congr_ae (.of_forall (fun z => mul_comm (F n k z) (F n i z)))))
  have summed := tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ
    (fun k _ => (pair i k).const_mul (coeff i*coeff k)))
  apply summed.congr
  intro n
  rw [linear_second_moment (P n) (F n) coeff (fun i => field_mem_two _ _ _ _)]
  simp only [sum_div,mul_div_assoc]
end GTAll.Prescribed
