import GTAll.AnnealedIndependentFactors

namespace GTAll.ERCenter
open Finset Complex Filter Topology

/-- Convergence of the full product of centered Bernoulli characteristic
factors for varying finite rows. The hypotheses are precisely the product
estimate's maximum-exposure and total-variance limits at the fixed argument. -/
theorem reference_characteristic_limit (ι : ℕ → Type*) [∀ n,Fintype (ι n)]
    (p u : ∀ n,ι n → ℝ) (m : ℕ → ℝ) {v : ℝ}
    (hp : ∀ n i,0≤p n i) (p1 : ∀ n i,p n i≤1) (exposure : ∀ n i,|u n i|≤m n)
    (vanish : Tendsto m atTop (𝓝 0))
    (variance : Tendsto (fun n => ∑ i,p n i*(1-p n i)*(u n i)^2) atTop (𝓝 v)) :
    Tendsto (fun n => ∏ i : ι n,((1-(p n i:ℂ))*Complex.exp (((-p n i*u n i:ℝ):ℂ)*I)+
      (p n i:ℂ)*Complex.exp ((((1-p n i)*u n i:ℝ):ℂ)*I))) atTop (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  let vₙ n : ℝ := ∑ i,p n i*(1-p n i)*(u n i)^2
  let F n : ℂ := ∏ i : ι n,((1-(p n i:ℂ))*Complex.exp (((-p n i*u n i:ℝ):ℂ)*I)+
      (p n i:ℂ)*Complex.exp ((((1-p n i)*u n i:ℝ):ℂ)*I))
  let G n := Complex.exp (-(vₙ n:ℂ)/2)
  have limV : Tendsto vₙ atTop (𝓝 v) := variance
  have limG : Tendsto G atTop (𝓝 (Complex.exp (-(v:ℂ)/2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp limV).neg.div_const 2)
  have small := vanish.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))
  have err : Tendsto (fun n => ‖F n-G n‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n => 2*m n*vₙ n) atTop (𝓝 0) by
        simpa only [mul_zero,zero_mul] using ((tendsto_const_nhds.mul vanish).mul limV : Tendsto _ _ (𝓝 (2*0*v))))
    filter_upwards [small] with n h
    simpa only [F,G,vₙ,Complex.ofReal_sum] using gaussian_product_error (p n) (u n) (hp n) (p1 n) (exposure n) h.le
  have diff : Tendsto (fun n => F n-G n) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr err
  simpa only [sub_add_cancel,zero_add] using diff.add limG

end GTAll.ERCenter
