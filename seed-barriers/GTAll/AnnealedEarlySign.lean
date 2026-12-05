import GTAll.AnnealedPhysicalRankTail
import GTAll.AnnealedMinimumLimit
import GTAll.AnnealedCDFContinuity
import GTAll.AnnealedSignSqueeze

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Rows GTAll.Marks GTAll.HitTimes GTAll.GaussianLimit

theorem original_early_sign_limit {d : ℕ → ℝ} (c q₀ L x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (large : 1+16*c/q₀<L) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (S : ∀ n,Finset (Fin n)) :
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let M (n : ℕ) := cutoff L n (d n)
    let k (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (M n)
    let C (n : ℕ) := height n (d n/n) (g n) (k n)
    let w (n : ℕ) := sqrt (n/(q n*d n^3))
    (∀ᶠ n in atTop,(S n).card=⌊C n+x*w n⌋₊) →
    Tendsto (fun n =>
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
      P.real {z | ∀ t≤M n,(0:ℝ)<((S n).card:ℝ)+lastingCount (S n) z.1 (fullTape (S n) z.1 z.2) t-t})
      atTop (𝓝 (standardCDF (x/sqrt c))) := by
  intro q g M k C w card
  let P n := (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
  let Z n := centeredCount (n:=n) (S n) (ν n) (μ n) (k n)
  let F n t (z : (Fin n → ℕ) × Innovations n (Fin n)) := ((S n).card:ℝ)+lastingCount (S n) z.1 (fullTape (S n) z.1 z.2) t-t
  let A n := (P n).real {z | ∀ t≤M n,0<F n t z}
  let H y n := (P n).real {z | -y≤Z n z/w n}
  let B ε n := (P n).real {z | ¬∃ j≤M n,(∀ t≤M n,F n j z≤F n t z) ∧ |F n j z-(x*w n+Z n z)|≤ε*w n}
  apply continuous_sign_limit A H B (fun y => standardCDF (y/sqrt c)) x
  · exact continuous_standardCDF.continuousAt.comp (continuousAt_id.div_const _)
  · intro y
    apply (manuscript_one_rank_cdf c q₀ L x cp qp large pos lower upper ν μ atoms edge S card y).congr'
    exact .of_forall (fun n => (original_centered_tail (S n) (k n) (w n) y (ν n) (μ n)).symm)
  · exact original_early_minimum_limit c q₀ L x cp qp large pos lower upper ν μ atoms edge S card
  · intro ε ep
    filter_upwards [atoms,pos,eventually_gt_atTop (0:ℕ)] with n ha dp nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have wp : 0<w n := sqrt_pos.mpr (div_pos np (mul_pos (qp.trans_le ha.2.2) (pow_pos dp _)))
    exact minimum_sign_bounds (P n) (F n) (Z n) (M n) x (w n) ε wp ep

end GTAll.ERCenter
