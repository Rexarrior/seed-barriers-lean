import GTAll.ReferencePhysicalCenterScales
import GTAll.ReferenceMinimumRectangle
namespace GTAll.Quenched
open Filter Topology Set MeasureTheory

/-- The sampled center used by the integer prefix test satisfies the stationary
identity and the curvature bounds on the entire rank interval, on one event
of probability tending to one. The two bounds also apply to ranks above F. -/
theorem original_cut_geometry {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    ∀ᶠ i in environmentFilter (referenceEnvironmentLaw ν μ),
      let N := (i.1:ℝ)
      let D := d i.1
      let v := empiricalCoefficients i
      let selected := selectedCenter (projectedCoefficients c D ((ν i.1).real {2}) i) N D B
      let H := B*N/D^4
      let L := (N-v.firstCount)/N
      let a := v.secondCount*(D/N)^2
      let s := 1+(D/N)*v.susceptibility
      let γ := v.susceptibility/N
      let t := (D/N)^2*v.third
      let m := (1/(2*c)/2)*D
      let R := retainedMass s (γ*selected.1) t selected.2
      RetainedCenter L a s γ t H selected.1 selected.2 ∧ a*R*(s-t*selected.2)=1 ∧
      0≤R ∧ m≤s-t*H ∧ t*R≤m^2/2 := by
  let lo := 1/(2*c)
  let hi := 1+2/c
  let g := 2/c
  let T := 2*B/c^3
  let ml := B*qmin/2
  let mh := 3*B/2
  have lop : 0<lo := by dsimp [lo]; positivity
  have mlp : 0<ml := by dsimp [ml]; positivity
  have dg := (component_window_rates pos lower upper).1
  have idx := environment_index_tendsto (referenceEnvironmentLaw ν μ)
  have band := actual_coefficients_in_band cp qp pos lower upper ν μ label edge two
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := uniform_retained_centers cp qp Bp largeB pos lower upper
  filter_upwards [idx.eventually all,band,idx.eventually two,idx.eventually (dg.eventually_ge_atTop 2),
    idx.eventually_gt_atTop 0,idx.eventually (dg.eventually_ge_atTop (2*T/lo)),
    idx.eventually (dg.eventually_gt_atTop (2*mh*g*hi)),idx.eventually (dg.eventually_ge_atTop (16*T/(ml*lo^3)))]
    with i alln ib qq d2 np bd₁ bd₂ bd₃
  dsimp only
  let v := empiricalCoefficients i
  let q := (ν i.1).real {2}
  have np' : 0<(i.1:ℝ) := by exact_mod_cast np
  have dp : 0<d i.1 := zero_lt_two.trans_le d2
  have q1 : q≤1 := measureReal_le_one
  obtain ⟨count,tw,ss,tt⟩ := ib.1
  have csl : 0≤1-v.firstCount*(d i.1/i.1) := by
    have pay := (abs_le.mp count).1
    by_contra! bad
    exact (not_le_of_gt (mul_neg_of_pos_of_neg dp bad)) (by linarith only [pay,cp])
  obtain ⟨k,F,cen,uniq,_,_,_,_,stat,_,_,_,_,_⟩ :=
    alln q v.firstCount v.secondCount v.susceptibility v.third qq q1 (Nat.cast_nonneg _) csl tw ss tt
  have existsC : ∃ y,v.centerAt i.1 (d i.1) B y := ⟨(k,F),cen⟩
  have picked : v.centerAt i.1 (d i.1) B (selectedCenter v i.1 (d i.1) B) := by
    rw [selectedCenter,dif_pos existsC]
    exact Classical.choose_spec existsC
  obtain ⟨ek,ef⟩ := uniq _ _ picked
  rw [ib.2]
  change RetainedCenter _ _ _ _ _ _ (selectedCenter v _ _ _).1 (selectedCenter v _ _ _).2 ∧ _
  rw [ek,ef]
  have b₁ := (div_le_iff₀ lop).mp bd₁
  have b₃ := (div_le_iff₀ (mul_pos mlp (pow_pos lop 3))).mp bd₃
  obtain ⟨sl,curve,_⟩ := reference_minimum_rectangle np' d2 cp qp qq q1 Bp csl tw ss tt largeB
    (b₁.trans_eq (mul_comm _ lo)) bd₂ (b₃.trans_eq (mul_comm _ (ml*lo^3))) k F cen
  have broad := retained_rectangle_inputs np' d2 cp (qp.trans_le qq) Bp csl tw ss tt
  obtain ⟨_,_,gn,_,tn,_,_,_,_,_⟩ := broad
  have mp := mul_pos (half_pos lop) dp
  have slope : 0<1+d i.1/i.1*v.susceptibility-(d i.1/i.1)^2*v.third*F :=
    mp.trans_le (sl.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left cen.2.1.2 tn) _))
  have ap : 0≤v.secondCount*(d i.1/i.1)^2 := mul_nonneg
    ((by positivity : 0≤(i.1:ℝ)*q/2).trans tw.1) (sq_nonneg _)
  refine ⟨cen,stat,?_,sl,curve⟩
  by_contra! neg
  have bad := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ap neg.le) slope.le
  linarith only [stat,bad]
end GTAll.Quenched
