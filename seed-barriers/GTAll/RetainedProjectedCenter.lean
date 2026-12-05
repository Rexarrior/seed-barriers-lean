import GTAll.RetainedCenterUniqueness

namespace GTAll.Quenched

/-- On the projected manuscript rectangle the center exists and both
coordinates are unique. The constants of the left quadratic envelope,
lower location, and upper mass depend only on c, B₀ and a lower bound
for q₂. The numerical size conditions involve none of the sampled counts. -/
theorem projected_center_geometry {n d c q qmin B M₁ M₂ S₂ S₃ : ℝ}
    (np : 0<n) (d2 : 2≤d) (cp : 0<c) (qp : 0<qmin) (qq : qmin≤q) (q1 : q≤1) (Bp : 0<B)
    (count : 0≤1-M₁*(d/n)) (two : M₂∈Set.Icc (n*q/2) (3*n*q/2))
    (sus : S₂∈Set.Icc (n/(2*c)) (2*n/c)) (third : S₃∈Set.Icc (n*d^2/(2*c^3)) (2*n*d^2/c^3)) :
    let H := B*n/d^4
    let s := 1+(d/n)*S₂
    let t := (d/n)^2*S₃
    let γ := S₂/n
    let M := M₂*(d/n)^2
    let L := (n-M₁)/n
    let lo := 1/(2*c)
    let hi := 1+2/c
    let g := 2/c
    let T := 2*B/c^3
    let mlo := B*qmin/2
    let mhi := 3*B/2
    4<mlo*lo^2 → 2*T≤lo*d → 2*mhi*g*hi<d → 16*T≤mlo*lo^3*d →
    ∃ k F, RetainedCenter L M s γ t H k F ∧
      (∀ j G,RetainedCenter L M s γ t H j G → j=k ∧ G=F) ∧ F∈Set.Ioo 0 H ∧
      M*retainedMass s (γ*k) t F*(s-t*F)=1 ∧ (lo/2)*d≤s-t*F ∧
      0≤retainedMass s (γ*k) t F ∧ retainedMass s (γ*k) t F≤2*H*d/(mlo*lo) ∧
      H/(mhi*hi*(hi+2*g))≤F ∧
      (∀ h : ℝ,0≤h → h≤F → (mlo*(lo/2)^2/4)*(F-h)^2/H≤retainedQueue (L*k) M s (γ*k) t h ∧
        retainedQueue (L*k) M s (γ*k) t h≤(mhi*hi^2/2)*(F-h)^2/H) := by
  let H := B*n/d^4
  let s := 1+(d/n)*S₂
  let t := (d/n)^2*S₃
  let γ := S₂/n
  let M := M₂*(d/n)^2
  let L := (n-M₁)/n
  let lo := 1/(2*c)
  let hi := 1+2/c
  let g := 2/c
  let T := 2*B/c^3
  let mlo := B*qmin/2
  let mhi := 3*B/2
  have d1 : 1≤d := by linarith only [d2]
  have dp := zero_lt_one.trans_le d1
  obtain ⟨Hp,half,gn,gmax,tn,tmax,low,up,mfirst,mlast⟩ :=
    retained_rectangle_inputs np d2 cp (qp.trans_le qq) Bp count two sus third
  have ml : mlo/(H*d^2)≤M := le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qq Bp.le) (by norm_num)) (by positivity)) mfirst
  have mh : M≤mhi/(H*d^2) := mlast.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) q1) (by norm_num)) (by positivity))
  have lop : 0<lo := by dsimp [lo]; positivity
  have hip : 0<hi := by dsimp [hi]; positivity
  have gp : 0≤g := by dsimp [g]; positivity
  have mp : 0<mlo := by dsimp [mlo]; positivity
  have mhp : 0<mhi := by dsimp [mhi]; positivity
  have Lp : 0<L := by change 1/2≤L at half; linarith only [half]
  have mp' : 0<M := (div_pos mp (mul_pos Hp (pow_pos dp 2))).trans_le ml
  have sp : 0<s := (mul_pos lop dp).trans_le low
  dsimp only
  intro largeB largeD largeD' size
  obtain ⟨k,F,_,center⟩ := retained_center_exists (s:=s) (γ:=γ) (t:=t) Lp mp'.le Hp.le
  obtain ⟨inner,stat,slope,mass,ρmax,small,Fmin⟩ := retained_location_payment Hp d1 lop hip gp mp mhp
    half gn gmax tn tmax low up ml mh largeB largeD largeD' size center
  change 2*T≤lo*d at largeD
  change t*H≤T at tmax
  change lo*d≤s at low
  have tSmall : t*H≤lo*d/2 := tmax.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((mul_comm T 2).le.trans largeD))
  have slH : (lo/2)*d≤s-t*H := (show (lo/2)*d=lo*d-lo*d/2 by ring).le.trans (sub_le_sub low tSmall)
  have early : t*H≤s := sub_nonneg.mp ((mul_pos (half_pos lop) dp).le.trans slH)
  refine ⟨k,F,center,?_,inner,stat,slope,mass,ρmax,Fmin,?_⟩
  · intro j G other
    have eq := retained_center_budget_unique Lp mp'.le sp.le gn tn
      early other center
    subst j
    exact ⟨rfl,(retained_center_rank_unique mp' tn dp (half_pos lop) center other slH small stat).symm⟩
  · intro h hn hf
    exact deadline_uniform_curve dp Hp (half_pos lop) hip.le mp tn inner.1.le mass ml mh slope up small
      center.2.2.1 stat hn hf

end GTAll.Quenched
