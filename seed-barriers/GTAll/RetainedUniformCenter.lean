import GTAll.RetainedProjectedCenter
import GTAll.RetainedBudgetScale
import GTAll.DeadlineUniformGrowth

namespace GTAll.Quenched
open Filter Topology Real

/-- Common sample-size threshold for existence and uniqueness, rank and budget
bounds, stationarity, and the two-sided left curvature estimate in §6. Every
choice of the four projected coefficients is quantified after this threshold. -/
theorem uniform_retained_centers {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin) (Bp : 0<B)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ a>0,∃ z>0,∃ b>0,∃ C>0,∀ᶠ n : ℕ in atTop,
    ∀ q M₁ M₂ S₂ S₃ : ℝ, qmin≤q → q≤1 → 0≤M₁ → 0≤1-M₁*(d n/n) →
    M₂∈Set.Icc (n*q/2) (3*n*q/2) → S₂∈Set.Icc (n/(2*c)) (2*n/c) →
    S₃∈Set.Icc (n*(d n)^2/(2*c^3)) (2*n*(d n)^2/c^3) →
    let H := B*n/(d n)^4
    let L := (n-M₁)/n
    let M := M₂*(d n/n)^2
    let s := 1+(d n/n)*S₂
    let γ := S₂/n
    let t := (d n/n)^2*S₃
    ∃ k F,RetainedCenter L M s γ t H k F ∧
      (∀ j G,RetainedCenter L M s γ t H j G → j=k ∧ G=F) ∧ a*H≤k ∧ k≤2*H ∧
      H/z≤F ∧ F∈Set.Ioo 0 H ∧ M*retainedMass s (γ*k) t F*(s-t*F)=1 ∧
      (1/(2*c)/2)*d n≤s-t*F ∧ s-t*F≤(1+2/c)*d n ∧ 0≤t*F ∧ t*F≤2*B/c^3 ∧
      ∀ h,0≤h → h≤F → b*(F-h)^2/H≤retainedQueue (L*k) M s (γ*k) t h ∧
        retainedQueue (L*k) M s (γ*k) t h≤C*(F-h)^2/H := by
  let lo := 1/(2*c)
  let hi := 1+2/c
  let g := 2/c
  let T := 2*B/c^3
  let m := B*qmin/2
  let Mx := 3*B/2
  let z := Mx*hi*(hi+2*g)
  let b := m*(lo/2)^2/4
  let C := Mx*hi^2/2
  let a := b/(z^2*(1+Mx*g^2))
  have lp : 0<lo := by dsimp [lo]; positivity
  have hp : 0<hi := by dsimp [hi]; positivity
  have gp : 0<g := by dsimp [g]; positivity
  have mp : 0<m := by dsimp [m]; positivity
  have xp : 0<Mx := by dsimp [Mx]; positivity
  have zp : 0<z := by dsimp [z]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have Cp : 0<C := by dsimp [C]; positivity
  have ap : 0<a := by dsimp [a]; positivity
  refine ⟨a,ap,z,zp,b,bp,C,Cp,?_⟩
  have dg := (component_window_rates positive lower upper).1
  have ns : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ns.eventually_gt_atTop 0,dg.eventually_ge_atTop 2,
    dg.eventually_ge_atTop (2*T/lo),dg.eventually_gt_atTop (2*Mx*g*hi),
    dg.eventually_ge_atTop (16*T/(m*lo^3))] with n np d2 big₁ big₂ big₃
  intro q M₁ M₂ S₂ S₃ qq q1 M₀ count two sus third
  have d1 : 1≤d n := by linarith only [d2]
  have dp := zero_lt_one.trans_le d1
  have w₁ := (div_le_iff₀ lp).mp big₁
  have w₃ := (div_le_iff₀ (mul_pos mp (pow_pos lp 3))).mp big₃
  have all := projected_center_geometry np d2 cp qp qq q1 Bp count two sus third largeB
    (w₁.trans_eq (mul_comm _ lo)) big₂ (w₃.trans_eq (mul_comm _ (m*lo^3)))
  obtain ⟨k,F,cen,uniq,inner,stat,sl,_,_,loc,curve⟩ := all
  have broad := retained_rectangle_inputs np d2 cp (qp.trans_le qq) Bp count two sus third
  obtain ⟨Hp,half,gn,gmax,tn,tH,_,sMax,_,hiM⟩ := broad
  have mx := hiM.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (show 0≤3*B by positivity) q1) (by norm_num)) (by positivity))
  have qpos := qp.trans_le qq
  have m2n : 0≤M₂ := (by positivity : 0≤(n:ℝ)*q/2).trans two.1
  have Lmax : ((n:ℝ)-M₁)/n≤1 := (div_le_one np).mpr (sub_le_self _ M₀)
  have at0 := (curve 0 le_rfl inner.1.le).1
  rw [sub_zero] at at0
  have both := retained_center_budget_scale cen Hp d1 half Lmax (mul_nonneg m2n (sq_nonneg _)) mx gn gmax bp zp loc at0
  have tFn := mul_nonneg tn inner.1.le
  exact ⟨k,F,cen,uniq,both.1,both.2,loc,inner,stat,sl,(sub_le_self _ tFn).trans sMax,tFn,
    (mul_le_mul_of_nonneg_left inner.2.le tn).trans tH,curve⟩

end GTAll.Quenched
