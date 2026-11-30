import GTAll.PrescribedWindowPhysicalOrdinary
import GTAll.PrescribedWindowNormalizedVariance
import GTAll.ReferenceWeightedSecondMoment

namespace GTAll.Prescribed
open MeasureTheory Filter Topology Finset Real GTAll.Clocks GTAll.GaussianLimit GTAll.Endpoints

/-- Scalar CLT at every deterministic exposure z~t_b for the original
joint law of thresholds and independent exponential lifetimes. It applies
to every sequence of actual seed identities of size o(n). -/
theorem physical_ordinary_gaussian (c C : ℝ) (cp : 0<c) (j : ∀ n,Fin n → ℕ)
    (d t z : ℕ → ℝ) (S : ∀ n,Finset (Fin n)) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (dg : Tendsto d atTop atTop) (wg : Tendsto (fun n : ℕ => sqrt (n*t n)) atTop atTop)
    (avg : ∀ᶠ n in atTop,mean (fun i => (j n i:ℝ))=d n)
    (env : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (qone : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n)
    (domain : ∀ᶠ n in atTop,0<t n ∧ 0≤z n ∧ z n<1)
    (rank : Tendsto (fun n => z n/t n) atTop (𝓝 1))
    (exposure : Tendsto (fun n => d n*z n) atTop (𝓝 0))
    (sparse : Tendsto (fun n : ℕ => ((S n).card:ℝ)/n) atTop (𝓝 0)) (x : ℝ) :
    let σ (n : ℕ) := d n*sqrt (n*t n)
    Tendsto (fun n => ((Measure.pi (fun i => clockRowLaw (j n i) (ν n))).map
       (ordinaryRankHeight (j n) (S n) ((ν n).real {1}) (z n) (σ n))).real (Set.Ici (-x)))
       atTop (𝓝 (standardCDF x)) := by
  classical
  intro σ
  let w (n : ℕ) := sqrt (n*t n)
  let b n (i : Fin n) := ordinaryRankMark (j n i) (ν n) (z n)
  let a n (i : Fin n) := if i∈S n then 0 else (j n i:ℝ)/σ n
  let p n (i : Fin n) := (1-c/d n)/d n*(1-(1-z n)^(j n i))
  let G (n : ℕ) := ∀ i,|a n i|≤2/w n
  have good : ∀ᶠ n in atTop,G n := by
    filter_upwards [dg.eventually (degree_band C),env,dg.eventually_gt_atTop 0,wg.eventually_gt_atTop 0] with n band e dp wp i
    change 0<w n at wp
    have bound := (band.2 _ (e i)).2
    have sig : 0<σ n := mul_pos dp wp
    by_cases seeded : i∈S n
    · simpa [a,seeded] using (div_nonneg (by norm_num : 0≤(2:ℝ)) wp.le)
    · simp only [a,seeded,if_false,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) sig.le)]
      rw [div_le_div_iff₀ sig wp]
      change (j n i:ℝ)*w n≤2*(d n*w n)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right bound wp.le
  let m (n : ℕ) := if G n then 2/w n else ∑ i,|a n i|
  have size n i : |a n i|≤m n := by
    by_cases h : G n
    · simpa [m,h] using h i
    · simpa [m,h] using single_le_sum (f:=fun i => |a n i|) (fun i _ => abs_nonneg _) (mem_univ i)
  have small : Tendsto m atTop (𝓝 0) := by
    have zero := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp wg).const_mul 2
    rw [mul_zero] at zero
    apply zero.congr'
    filter_upwards [good] with n h
    simp [m,h,div_eq_mul_inv,w,Function.comp_apply]
  have limit := prescribed_leading_variance_limit c C cp j d t z S dg avg env
    (domain.mono fun _ h => ⟨h.1,h.2.1,h.2.2.le⟩) rank exposure sparse
  have var : Tendsto (fun n => ∑ i,(b n i).real {true}*(1-(b n i).real {true})*(a n i)^2) atTop (𝓝 1) := by
    apply limit.congr'
    filter_upwards [domain,qone,eventually_gt_atTop (0:ℕ)] with n h q np
    have vsq : (σ n)^2 = (n:ℝ)*(d n)^2*t n := by
      dsimp only [σ]; rw [mul_pow,sq_sqrt (mul_nonneg (Nat.cast_nonneg _) h.1.le)]; ring
    have atoms i : (b n i).real {true}=p n i := by
      change (ordinaryRankMark _ _ _).real {true}=_
      rw [ordinary_rank_parameter _ _ h.2.1 h.2.2,q]
    have indices : univ \ S n = univ.filter (fun i => i∉S n) := by ext i; simp
    rw [←vsq,Finset.sum_div,indices,sum_filter]
    apply sum_congr rfl
    intro i _
    rw [atoms]
    by_cases seed : i∈S n
    · simp [a,seed]
    · simp only [a,seed,not_false_eq_true,if_true,if_false,div_pow,p]
      ring
  have tail := weighted_gaussian_tail_limit (fun n => Fin n) b a m (by norm_num : 0<(1:ℝ)) size small var x
  simp only [sqrt_one,div_one] at tail
  apply tail.congr'
  filter_upwards [domain] with n h
  rw [ordinary_rank_height_distribution (j n) (S n) (ν n) h.2.1 h.2.2]

end GTAll.Prescribed
