import GTAll.TypedEqualClassCoefficients
namespace GTAll.TypedMargin
open Set Finset Filter Topology MeasureTheory Real GTAll.Prescribed GTAll.ERCenter

/-- For either assignment printed in the example all three atom weights
are eventually honest probabilities, even for q arbitrarily close to one.
The two thresholds have exactly the same unconditional marginal law. -/
theorem equal_class_assignments_eventually_legal {d : ℕ → ℝ} (grow : Tendsto d atTop atTop) {q : ℝ} (qp : 0<q) (q1 : q<1) :
    let p n := (1-1/d n)/d n
    let h n := (1/4:ℝ)/d n
    ∀ᶠ n in atTop,0≤p n-h n ∧ 0≤p n+h n ∧ p n-h n+q≤1 ∧ p n+h n+q≤1 ∧
      (2:ENNReal)⁻¹ • thresholdThreeAtoms (p n+h n) q + (2:ENNReal)⁻¹ • thresholdThreeAtoms (p n-h n) q =
        thresholdThreeAtoms (p n) q := by
  intro p h
  have inv := tendsto_inv_atTop_zero.comp grow
  have p0 : Tendsto p atTop (𝓝 0) := by
    simpa only [p,one_div,div_eq_mul_inv,mul_zero,one_mul,Function.comp_apply] using
      ((show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub inv).mul inv
  have h0 : Tendsto h atTop (𝓝 0) := by simpa only [h,div_eq_mul_inv,mul_zero] using inv.const_mul (1/4:ℝ)
  have limit := (p0.add h0).add_const q
  simp only [zero_add] at limit
  filter_upwards [limit.eventually (gt_mem_nhds q1),grow.eventually_gt_atTop 2] with n ok dn
  have dp : 0<d n := by linarith only [dn]
  have hi : 1/d n<1/2 := one_div_lt_one_div_of_lt (by norm_num) dn
  have lower : 0≤p n-h n := by
    dsimp only [p,h]
    rw [←sub_div]
    exact div_nonneg (by linarith only [hi]) dp.le
  have hn : 0≤h n := by dsimp only [h]; positivity
  have upper : 0≤p n+h n := by linarith only [lower,hn]
  have room : p n-h n+q≤1 := by linarith only [ok,hn]
  exact ⟨lower,upper,room,ok.le,threshold_marginal_for_equal_classes lower upper qp.le ok.le room⟩

/-- The signed shifts t=±1/4 yield different leading limits for the
deficit and seed barrier even though the threshold marginal agrees exactly. -/
theorem two_distinct_equal_marginal_constants {d : ℕ → ℝ} (grow : Tendsto d atTop atTop)
    (q : ℝ) (qp : 0<q) :
    let p n := (1-1/d n)/d n
    let b (t : ℝ) n := 1-p n*(d n-1+1/d n)-t*(2*d n-1)/(d n)^2
    let k (t : ℝ) n := (q-p n)*((d n)^3-3*(d n)^2+5*d n-3)/d n-3*t*(d n-1)^2/(d n)^2
    let A (t : ℝ) n := (b t n)^2/(2*k t n)
    Tendsto (fun n => d n*b (1/4) n) atTop (𝓝 (3/2)) ∧
    Tendsto (fun n => d n*b (-1/4) n) atTop (𝓝 (5/2)) ∧
    Tendsto (fun n => (d n)^4*A (1/4) n) atTop (𝓝 ((3/2)^2/(2*q))) ∧
    Tendsto (fun n => (d n)^4*A (-1/4) n) atTop (𝓝 ((5/2)^2/(2*q))) := by
  intro p b k A
  have high := equal_class_barrier_limits grow q (1/4) qp
  have low := equal_class_barrier_limits grow q (-1/4) qp
  norm_num [b,k,A,p] at high low ⊢
  exact ⟨high.1,low.1,high.2.2,low.2.2⟩
end GTAll.TypedMargin
