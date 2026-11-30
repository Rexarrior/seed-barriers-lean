import GTAll.PrescribedBrownianLinearVariance
import GTAll.PrescribedBrownianProjectionMoments
import GTAll.PrescribedCategoricalArray

namespace GTAll.Prescribed
open MeasureTheory Filter Topology Finset Real GTAll.Clocks GTAll.ERCenter

/-- The joint characteristic functions of the actual centered field converge
to the Brownian finite-dimensional characteristic functions, for arbitrary
nonnegative times (allowing repetitions and the origin) and real test vectors.
All coordinates are evaluated on one set of original clocks and thresholds. -/
theorem physical_brownian_finite_characteristic (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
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
      Tendsto (fun n => ∫ z,Complex.exp (((((d n*a n)⁻¹*(∑ i,m i*ordinaryField (j n) (S n) (ν n) (t i*u n) z)):ℝ):ℂ)*Complex.I)
        ∂Measure.pi (fun i => clockRowLaw (j n i) (ν n))) atTop
        (𝓝 (Complex.exp (-((∑ i,∑ l,(m i*m l)*min (t i) (t l):ℝ):ℂ)/2))) := by
  classical
  intro A a u X cap I inst t m tn
  let T n i := t i*u n
  let P n (i : Fin n) := clockRowLaw (j n i) (ν n)
  let marks n i (z : (Fin (j n i) → ℝ) × ℕ) (l : I) := firstOrdinaryHit (j n i) (T n l) z
  let p n i (x : I → Bool) := ((P n i).map (marks n i)).real {x}
  let y n i (x : I → Bool) := if i∈S n then (0:ℝ) else
    ∑ l,m l*((if x l then (j n i:ℝ) else 0)-ordinaryMean (j n i) (ν n) (T n l))
  let h n := (d n*a n)⁻¹
  let L := ∑ i,|m i|
  let M n := 2*L/a n
  let V := ∑ i,∑ l,(m i*m l)*min (t i) (t l)
  have ln : 0≤L := sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨k,_,_,kp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have band : ∀ᶠ n in atTop,k*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n h deg atms nz
    have mo := h n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) atms.1 atms.2.1 atms.2.2
    exact ⟨mo.1,mo.2.1⟩
  have ag := (brownian_scales kp dg growth band).1
  have limM : Tendsto M atTop (𝓝 0) := by
    simpa only [M,div_eq_mul_inv,mul_zero] using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ag).const_mul (2*L)
  have caps : ∀ᶠ n in atTop,∀ i,(j n i:ℝ)≤2*d n := by
    filter_upwards [degrees,dg.eventually_gt_atTop 0,dg.eventually_ge_atTop (|C|^2)] with n deg dp big
    have bound := sqrt_le_sqrt big
    rw [sqrt_sq (abs_nonneg C)] at bound
    have r := mul_le_mul_of_nonneg_right ((le_abs_self C).trans bound) (sqrt_nonneg (d n))
    rw [mul_self_sqrt dp.le] at r
    intro i; linarith only [(abs_le.mp (deg.2.2 i)).2,r]
  have mom n := physical_projection_row_moments (j n) (S n) (ν n) (T n) m
  have rows : ∀ᶠ n in atTop,0≤M n ∧ ∀ i,(∀ x,0≤p n i x) ∧ (∑ x,p n i x)=1 ∧
      (∑ x,p n i x*(h n*y n i x))=0 ∧ ∀ x,|h n*y n i x|≤M n := by
    filter_upwards [dg.eventually_gt_atTop 0,ag.eventually_gt_atTop 0,caps] with n dp ap deg
    have hn : 0≤h n := (inv_pos.mpr (mul_pos dp ap)).le
    refine ⟨by dsimp only [M]; positivity,?_⟩
    intro i
    obtain ⟨non,mass,zero,jump⟩ := (mom n).1 i
    change (∑ x,p n i x*y n i x)=0 at zero
    refine ⟨non,mass,?_,?_⟩
    · rw [show (∑ x,p n i x*(h n*y n i x))=h n*(∑ x,p n i x*y n i x) by rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring),zero,mul_zero]
    · intro x
      rw [abs_mul,abs_of_nonneg hn]
      have row := (jump x).trans (mul_le_mul_of_nonneg_left (deg i) ln)
      apply (mul_le_mul_of_nonneg_left row hn).trans_eq
      dsimp only [h,M]; field_simp; ring
  have var := physical_brownian_finite_linear_variance c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms X cap I t m tn
  have vlim : Tendsto (fun n => ∑ i,∑ x,p n i x*(h n*y n i x)^2) atTop (𝓝 V) := by
    apply var.congr
    intro n
    have m2 := (mom n).2
    change (∑ i,∑ x,p n i x*(y n i x)^2)=_ at m2
    rw [←m2]
    change (∑ i,∑ x,p n i x*(y n i x)^2)/(d n*a n)^2=_
    simp only [div_eq_mul_inv,sum_mul,mul_pow,h,inv_pow]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl (fun x _ => by ring)
  have result := categorical_array_product_limit (fun n => Fin n) (fun _ _ => I → Bool) p
    (fun n i x => h n*y n i x) M V limM rows vlim
  exact result.congr (fun n => (physical_linear_projection_factors (j n) (S n) (ν n) (T n) m (h n)).symm)
end GTAll.Prescribed
