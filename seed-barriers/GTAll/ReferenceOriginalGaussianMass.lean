import GTAll.ReferencePhysicalCenterScales
import GTAll.ReferenceVarianceRatios
import GTAll.AnnealedWindowScales

namespace GTAll.Quenched
open Filter Topology MeasureTheory Set Real

/-- The leading variance equivalent in the reference Gaussian proof is valid
in probability on the actual graph and label environment, uniformly along
any bounded seed coordinate. Both the floor at the stationary rank and the
change in the slope caused by the perturbed budget are included. -/
theorem original_reference_gaussian_mass {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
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
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let M i := (v i).secondCount*(D i/N i)^2
    let mass i a := retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*a) ((D i/N i)^2*(v i).third) (F i)
    let w i := sqrt (N i/(q i*(D i)^3))
    ∀ (a : EnvironmentPoint → ℝ) (X : ℝ),(∀ᶠ i in l,|(a i-k i)/w i|≤X) →
      Tendsto (fun i => (M i*mass i (a i))/(c/D i)) l (𝓝 1) ∧
      Tendsto (fun i => (M i*mass i (a i))^2*(D i/N i)*(⌊F i⌋₊:ℝ)*empiricalPower 3 i/
        (N i/(q i*(D i)^3))) l (𝓝 c) := by
  intro P l N D q v k F M mass w a X coords
  let idx := environment_index_tendsto P
  have scales := original_reference_center_scales cp qp Bp largeB pos lower upper ν μ label edge two
  have rates := component_window_rates pos lower upper
  have band := actual_coefficients_in_band cp qp pos lower upper ν μ label edge two
  obtain ⟨s₂,s₃,m₂,_⟩ := original_environment_limits cp qp pos lower upper ν μ label edge two
  let g i := (v i).susceptibility/N i
  let L i := (v i).secondCount/(N i*q i)
  have gl : Tendsto g l (𝓝 (1/c)) := by
    apply s₂.congr'
    filter_upwards [band] with i h
    simp [g,v,h.2,empiricalCoefficients,N,D,q]
  have Ll : Tendsto L l (𝓝 1) := by
    apply m₂.congr'
    filter_upwards [band] with i h
    simp [L,v,h.2,empiricalCoefficients,N,D,q]
  have env : ∀ᶠ i in l,0<N i ∧ 0<D i ∧ 0<q i := by
    filter_upwards [idx.eventually_gt_atTop 0,idx.eventually pos,idx.eventually two] with i n d qr
    exact ⟨by dsimp only [N]; exact_mod_cast n,d,qp.trans_le qr⟩
  have wi : Tendsto (fun i => (w i)⁻¹) l (𝓝 0) :=
    (GTAll.ERCenter.width_inverse_limit (q:=fun n => (ν n).real {2})
      (pos.mono fun _ h => ⟨h.le,measureReal_nonneg,measureReal_le_one⟩) rates.2.2).comp idx
  have diff : Tendsto (fun i => ((a i-k i)/w i)*(w i)⁻¹) l (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ (by simpa only [mul_zero] using wi.const_mul X)
    filter_upwards [coords] with i h
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sqrt_nonneg _))
  have perturb := (((Ll.mul gl).div_const c).mul diff)
  rw [mul_zero] at perturb
  have slope0 : Tendsto (fun i => M i*mass i (k i)/(c/D i)) l (𝓝 1) := scales.2.2.2
  have slope : Tendsto (fun i => M i*mass i (a i)/(c/D i)) l (𝓝 1) := by
    have total := slope0.add perturb
    rw [add_zero] at total
    apply total.congr'
    filter_upwards [env] with i e
    obtain ⟨np,dp,qpp⟩ := e
    have wsp : 0<w i := sqrt_pos.mpr (div_pos np (mul_pos qpp (pow_pos dp 3)))
    have w2 : (w i)^2=N i/(q i*(D i)^3) := sq_sqrt (div_pos np (mul_pos qpp (pow_pos dp 3))).le
    change M i*mass i (k i)/(c/D i)+(L i*g i/c)*(((a i-k i)/w i)*(w i)⁻¹)=_
    rw [show (a i-k i)/w i*(w i)⁻¹=(a i-k i)/(w i)^2 by rw [div_eq_mul_inv,div_eq_mul_inv,←inv_pow,pow_two]; ring,w2]
    dsimp only [mass,retainedMass,M,L,g]
    field_simp [np.ne',dp.ne',qpp.ne',cp.ne']; ring
  have grow : Tendsto (fun i => c^2*N i/(q i*(D i)^4)) l atTop := by
    apply tendsto_atTop.mpr
    intro y
    let A := max 1 y
    have ap : 0<A := zero_lt_one.trans_le (le_max_left _ _)
    have small := (rates.2.1.comp idx).eventually (gt_mem_nhds (div_pos (sq_pos_of_pos cp) ap))
    filter_upwards [small,env] with i hi e
    obtain ⟨np,dp,qpp⟩ := e
    change D i^4/N i<c^2/A at hi
    apply (le_max_right 1 y).trans
    apply (le_div_iff₀ (mul_pos qpp (pow_pos dp 4))).mpr
    have q1 : q i≤1 := measureReal_le_one
    have A1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg dp.le 4) q1) ap.le
    have ext := (div_lt_div_iff₀ np ap).mp hi
    linarith only [A1,ext]
  have third : Tendsto (fun i => empiricalPower 3 i/(N i*(D i)^2/c^3)) l (𝓝 1) := by
    have id := s₃.mul_const (c^3)
    rw [one_div_mul_cancel (pow_ne_zero 3 cp.ne')] at id
    exact id.congr' (.of_forall fun _ => by dsimp only [N,D]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring)
  exact ⟨slope,reference_variance_scale_limit c cp N D q (fun i => M i*mass i (a i)) F (empiricalPower 3) env slope scales.2.1 grow third⟩

end GTAll.Quenched
