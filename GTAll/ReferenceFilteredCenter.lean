import GTAll.RetainedCenterRatios
import GTAll.RetainedUniformCenter

namespace GTAll.Quenched
open Real Filter Topology

/-- Stationarity and zero mass-height equations imply all four scaled center limits
on arbitrary varying-environment filters, with the sample size itself a coordinate. -/
theorem filtered_empirical_center {ι : Type*} {l : Filter ι} (N : ι → ℕ) (Ns : Tendsto N l atTop) {c B : ℝ} (cp : 0<c) (Bp : 0<B)
    (d q M₁ M₂ S₂ S₃ k F : ι → ℝ) (dg : Tendsto d l atTop)
    (sus : Tendsto (fun i : ι => S₂ i/(N i)) l (𝓝 (1/c)))
    (m₂ : Tendsto (fun i : ι => M₂ i/((N i:ℝ)*q i)) l (𝓝 1)) :
    let L (i : ι) := ((N i:ℝ)-M₁ i)/(N i)
    let M (i : ι) := M₂ i*(d i/(N i))^2
    let s (i : ι) := 1+(d i/(N i))*S₂ i
    let g (i : ι) := S₂ i/(N i)
    let t (i : ι) := (d i/(N i))^2*S₃ i
    let R i := retainedMass (s i) (g i*k i) (t i) (F i)
    let t₀ (i : ι) := c*(N i:ℝ)/(q i*(d i)^3)
    let h₀ (i : ι) := c^2*(N i:ℝ)/(q i*(d i)^4)
    (∀ᶠ i in l,0<q i ∧ q i≤1 ∧ 0≤M₁ i ∧ M₁ i*(d i/(N i))≤1 ∧ 0<L i ∧
      0≤g i ∧ g i≤2/c ∧ 0≤k i ∧ k i≤2*(B*(N i:ℝ)/(d i)^4) ∧
      0≤t i*F i ∧ t i*F i≤2*B/c^3 ∧ 0<s i-t i*F i ∧
      retainedQueue (L i*k i) (M i) (s i) (g i*k i) (t i) (F i)=0 ∧ M i*R i*(s i-t i*F i)=1) →
    Tendsto (fun i => R i/t₀ i) l (𝓝 1) ∧ Tendsto (fun i => F i/h₀ i) l (𝓝 1) ∧
    Tendsto (fun i => k i/(h₀ i/2)) l (𝓝 1) ∧ Tendsto (fun i => M i*R i/(c/d i)) l (𝓝 1) := by
  intro L M s g t R t₀ h₀ env
  have good := (env.and (dg.eventually_gt_atTop 0)).and (Ns.eventually_gt_atTop 0)
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have err := inv.const_mul (2*B/c^3)
  rw [mul_zero] at err
  have penalty : Tendsto (fun i => t i*F i/d i) l (𝓝 0) := by
    apply squeeze_zero' _ _ err
    · filter_upwards [good] with i h
      obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,tn,_⟩,dp⟩,_⟩ := h
      exact div_nonneg tn dp.le
    · filter_upwards [good] with i h
      obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,tu,_⟩,dp⟩,_⟩ := h
      exact (div_le_div_of_nonneg_right tu dp.le).trans_eq (by dsimp only [Function.comp_apply]; ring)
  have head : Tendsto (fun i => s i/d i) l (𝓝 (1/c)) := by
    have h := inv.add sus
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [good] with i h
    have np : 0<(N i:ℝ) := by exact_mod_cast h.2
    dsimp only [s,Function.comp_apply]; field_simp [np.ne',h.1.2.ne']; ring
  let slope i := (s i-t i*F i)*c/d i
  let av i := (s i-t i*F i/2)*c/d i
  have sl : Tendsto slope l (𝓝 1) := by
    convert (head.sub penalty).mul_const c using 1
    · ext i; dsimp only [slope]; ring
    · field_simp
  have avl : Tendsto av l (𝓝 1) := by
    convert (head.sub (penalty.div_const 2)).mul_const c using 1
    · ext i; dsimp only [av]; ring
    · field_simp
  have rr : Tendsto (fun i => R i/t₀ i) l (𝓝 1) := by
    have pr := ((m₂.mul sl).inv₀ (by norm_num : (1:ℝ)*1≠0))
    simp only [one_mul,inv_one] at pr
    apply pr.congr'
    filter_upwards [good] with i h
    obtain ⟨⟨⟨qp,_,_,_,_,_,_,_,_,_,_,sp,_,stat⟩,dp⟩,nz⟩ := h
    have np : 0<(N i:ℝ) := by exact_mod_cast nz
    have mv : M i≠0 := by intro z; rw [z,zero_mul,zero_mul] at stat; norm_num at stat
    have mp : M₂ i≠0 := by intro z; apply mv; simp [M,z]
    change (M₂ i/((N i:ℝ)*q i)*slope i)⁻¹=R i/t₀ i
    have nzA : M₂ i/((N i:ℝ)*q i)*slope i≠0 := mul_ne_zero (div_ne_zero mp (mul_ne_zero np.ne' qp.ne'))
      (div_ne_zero (mul_ne_zero sp.ne' cp.ne') dp.ne')
    rw [←one_div,div_eq_iff nzA]
    calc (1:ℝ) = M i*R i*(s i-t i*F i) := stat.symm
         _ = (R i/t₀ i)*(M₂ i/((N i:ℝ)*q i)*slope i) := by dsimp only [M,t₀,slope]; field_simp; ring
  have intercept : Tendsto (fun i => (g i*k i)/t₀ i) l (𝓝 0) := by
    have cap := inv.const_mul (4*B/c^2)
    rw [mul_zero] at cap
    apply squeeze_zero' _ _ cap
    · filter_upwards [good] with i h
      obtain ⟨⟨⟨qp,_,_,_,_,gn,_,kn,_⟩,dp⟩,nz⟩ := h
      exact div_nonneg (mul_nonneg gn kn) (by dsimp [t₀]; positivity)
    · filter_upwards [good] with i h
      obtain ⟨⟨⟨qp,q1,_,_,_,gn,gu,kn,ku,_⟩,dp⟩,nz⟩ := h
      have np : 0<(N i:ℝ) := by exact_mod_cast nz
      have pos : 0<t₀ i := by dsimp [t₀]; positivity
      have price := div_le_div_of_nonneg_right (mul_le_mul gu ku kn (by positivity)) pos.le
      apply price.trans
      calc (2/c)*(2*(B*(N i:ℝ)/d i^4))/t₀ i = (4*B/c^2)*(d i)⁻¹*q i := by dsimp [t₀]; field_simp; ring
           _ ≤ _ := mul_le_of_le_one_right (by positivity) q1
  have leaf : Tendsto L l (𝓝 1) := by
    have el : Tendsto (fun i : ι => M₁ i/(N i)) l (𝓝 0) := by
      apply squeeze_zero' _ _ inv
      · filter_upwards [good] with i h; exact div_nonneg h.1.1.2.2.1 (Nat.cast_nonneg (N i))
      · filter_upwards [good] with i h
        have cnt := h.1.1.2.2.2.1
        change M₁ i/(N i)≤(d i)⁻¹
        rw [inv_eq_one_div]
        apply (le_div_iff₀ h.1.2).mpr
        exact (show M₁ i/(N i)*d i=M₁ i*(d i/(N i)) by ring).le.trans cnt
    have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub el
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [good] with i h
    have np : 0<(N i:ℝ) := by exact_mod_cast h.2
    dsimp [L]; field_simp
  have eq := good.mono (fun i h => by
    obtain ⟨⟨⟨qp,_,_,_,lp,_,_,_,_,tn,_,sp,zero,stat⟩,dp⟩,nz⟩ := h
    have np : 0<(N i:ℝ) := by exact_mod_cast nz
    exact stationary_center_ratios (n:=(N i:ℝ)) np cp dp qp lp sp (sub_pos.mpr ((half_le_self tn).trans_lt (sub_pos.mp sp))) zero stat)
  have both := center_ratio_limits rr intercept avl sl leaf (eq.mono fun _ h => h.1) (eq.mono fun _ h => h.2)
  refine ⟨rr,both.1,both.2,?_⟩
  have slinv := sl.inv₀ (by norm_num : (1:ℝ)≠0)
  rw [inv_one] at slinv
  apply slinv.congr'
  filter_upwards [good] with i h
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,sp,_,stat⟩,dp⟩,_⟩ := h
  have nonzero : slope i≠0 := div_ne_zero (mul_ne_zero sp.ne' cp.ne') dp.ne'
  rw [←one_div,div_eq_iff nonzero]
  calc (1:ℝ) = M i*R i*(s i-t i*F i) := stat.symm
       _ = M i*R i/(c/d i)*slope i := by dsimp only [slope]; field_simp; ring

end GTAll.Quenched
