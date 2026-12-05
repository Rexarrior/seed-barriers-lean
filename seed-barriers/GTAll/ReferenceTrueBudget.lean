import GTAll.ReferencePhysicalCenterScales

namespace GTAll.Quenched
open MeasureTheory Filter Topology Real GTAll.Marks

/-- The actual selected comparison budget is O(n/d⁴) throughout every
fixed band in w_q units, uniformly for the varying second-atom probability. -/
theorem bounded_reference_budget {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let w i := sqrt (N i/(q i*(D i)^3))
    ∀ (a : EnvironmentPoint → ℝ) (X : ℝ),(∀ᶠ i in l,|(a i-k i)/w i|≤X) →
      ∀ᶠ i in l,a i≤(c^2/qmin+|X|)*N i/(D i)^4 := by
  intro P l N D q v k w a X co
  have idx := environment_index_tendsto P
  have cts := (original_reference_center_scales cp qp Bp largeB pos lower upper ν μ label edge two).2.2.1
  have dg := (component_window_rates pos lower upper).1
  have seven (n : ℕ) : ((n:ℝ)^((7:ℝ)⁻¹))^7=(n:ℝ) := rpow_inv_natCast_pow (Nat.cast_nonneg n) (by decide)
  have h7 : Tendsto (fun n : ℕ => (d n)^7/n) atTop (𝓝 0) := by
    simpa only [div_pow,seven,zero_pow (by decide : 7≠0)] using upper.pow 7
  filter_upwards [cts.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),co,idx.eventually (dg.eventually_ge_atTop 1),
    idx.eventually (h7.eventually (gt_mem_nhds qp)),idx.eventually two,idx.eventually_gt_atTop 0] with i center cut d1 price lb np
  have nr : 0<N i := by dsimp [N]; exact_mod_cast np
  have dp : 0<D i := zero_lt_one.trans_le d1
  have qq : 0<q i := qp.trans_le lb
  let unit := N i/(D i)^4
  have up : 0<unit := div_pos nr (pow_pos dp 4)
  let h := c^2*N i/(q i*(D i)^4)
  have hp : 0<h := div_pos (mul_pos (sq_pos_of_pos cp) nr) (mul_pos qq (pow_pos dp 4))
  change k i/(h/2)<2 at center
  have near : k i≤h := by linarith only [(div_lt_iff₀ (half_pos hp)).mp center]
  have cap : h≤c^2/qmin*unit := by
    dsimp only [h,unit]
    rw [show c^2/qmin*(N i/(D i)^4)=c^2*N i/(qmin*(D i)^4) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) nr.le) (mul_pos qp (pow_pos dp 4)) (mul_le_mul_of_nonneg_right lb (pow_nonneg dp.le 4))
  have scale : w i≤unit := by
    have num : (D i)^5≤N i*q i :=
      (pow_le_pow_right₀ d1 (by decide : 5≤7)).trans (((div_lt_iff₀ nr).mp price).le.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right lb nr.le))
    apply (sqrt_le_iff).mpr
    refine ⟨up.le,(div_le_iff₀ (mul_pos qq (pow_pos dp 3))).mpr ?_⟩
    have eq : unit^2*(q i*(D i)^3)=N i*(N i*q i)/(D i)^5 := by dsimp only [unit]; field_simp [dp.ne']; ring
    rw [eq,le_div_iff₀ (pow_pos dp 5)]
    exact mul_le_mul_of_nonneg_left num nr.le
  have wp : 0<w i := sqrt_pos.mpr (div_pos nr (mul_pos qq (pow_pos dp 3)))
  have coord := (div_le_iff₀ wp).mp ((le_abs_self _).trans cut)
  have wx := mul_le_mul (le_abs_self X) scale wp.le (abs_nonneg X)
  change a i≤(c^2/qmin+|X|)*N i/(D i)^4
  calc a i ≤ c^2/qmin*unit+|X| *unit := by linarith only [coord,near,cap,wx]
       _ = _ := by dsimp only [unit]; ring

end GTAll.Quenched
