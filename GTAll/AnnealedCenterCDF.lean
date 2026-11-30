import GTAll.AnnealedPhysicalRankDistribution

namespace GTAll.ERCenter
open MeasureTheory Topology Filter GTAll.Rows GTAll.GaussianLimit Real

/-- Full one-rank Gaussian CDF limit at the manuscript's genuine maximizing
rank. The shift x in the seed budget and the test threshold y are arbitrary
fixed reals, and the varying threshold-two mass need not converge. -/
theorem manuscript_one_rank_cdf {d : ℕ → ℝ} (c q₀ L x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (large : 1+16*c/q₀<L) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (S : ∀ n,Finset (Fin n)) :
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let r (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n))
    let C (n : ℕ) := height n (d n/n) (g n) (r n)
    let w (n : ℕ) := sqrt (n/(q n*d n^3))
    (∀ᶠ n in atTop,(S n).card=⌊C n+x*w n⌋₊) → ∀ y : ℝ,
      Tendsto (fun n => (normalizedRankProbability (S n) (r n) (w n) (ν n) (μ n) : Measure ℝ).real (Set.Ici (-y))) atTop
        (𝓝 (standardCDF (y/sqrt c))) := by
  intro q g r C w sc y
  let P n := normalizedRankProbability (S n) (r n) (w n) (ν n) (μ n)
  have chars := manuscript_center_transform c q₀ L x cp qp large pos lower upper ν μ atoms edge S sc
  have var := manuscript_center_variance c q₀ L x cp qp large pos lower upper ν atoms
  apply gaussian_upper_tail_limit P cp _ (c+1) (by linarith) _ y
  · intro ξ
    refine (chars ξ).congr' ?_
    filter_upwards [edge] with n h
    have cf := physical_normalized_cf (S n) (r n) (w n) ξ (ν n) (μ n)
    dsimp only at cf ⊢
    rw [h] at cf
    exact cf.symm
  · have bd := var.eventually (gt_mem_nhds (show c<c+1 by linarith))
    filter_upwards [edge,sc,bd] with n h card small
    have moment := physical_normalized_moment (S n) (r n) (w n) (ν n) (μ n)
    refine ⟨moment.1,moment.2.le.trans ?_⟩
    have m : Fintype.card {v : Fin n // v∉S n}=n-(S n).card := by simp [Fintype.card_subtype_compl]
    have le : (S n).card≤n := by simpa using (S n).card_le_univ
    rw [m,Nat.cast_sub le,card,h]
    exact small.le

end GTAll.ERCenter
