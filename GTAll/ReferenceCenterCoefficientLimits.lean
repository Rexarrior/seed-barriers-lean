import GTAll.RetainedCenterRatios
import GTAll.RetainedUniformCenter

namespace GTAll.Quenched
open Real Filter Topology

/-- For any sequence of the true empirical centers on the high-probability
coefficient rectangle, convergence of the two measured coefficients yields
the three center equivalents. The rank and center themselves are not assumed
asymptotic. q₂ is allowed to oscillate. -/
theorem empirical_center_equivalents {c B : ℝ} (cp : 0<c) (Bp : 0<B)
    (d q M₁ M₂ S₂ S₃ k F : ℕ → ℝ) (dg : Tendsto d atTop atTop)
    (sus : Tendsto (fun n : ℕ => S₂ n/n) atTop (𝓝 (1/c)))
    (m₂ : Tendsto (fun n : ℕ => M₂ n/(n*q n)) atTop (𝓝 1)) :
    let L (n : ℕ) := ((n:ℝ)-M₁ n)/n
    let M (n : ℕ) := M₂ n*(d n/n)^2
    let s (n : ℕ) := 1+(d n/n)*S₂ n
    let g (n : ℕ) := S₂ n/n
    let t (n : ℕ) := (d n/n)^2*S₃ n
    let R n := retainedMass (s n) (g n*k n) (t n) (F n)
    let t₀ (n : ℕ) := c*n/(q n*(d n)^3)
    let h₀ (n : ℕ) := c^2*n/(q n*(d n)^4)
    (∀ᶠ n in atTop,0<q n ∧ q n≤1 ∧ 0≤M₁ n ∧ M₁ n*(d n/n)≤1 ∧ 0<L n ∧
      0≤g n ∧ g n≤2/c ∧ 0≤k n ∧ k n≤2*(B*n/(d n)^4) ∧
      0≤t n*F n ∧ t n*F n≤2*B/c^3 ∧ 0<s n-t n*F n ∧
      retainedQueue (L n*k n) (M n) (s n) (g n*k n) (t n) (F n)=0 ∧ M n*R n*(s n-t n*F n)=1) →
    Tendsto (fun n => R n/t₀ n) atTop (𝓝 1) ∧ Tendsto (fun n => F n/h₀ n) atTop (𝓝 1) ∧
    Tendsto (fun n => k n/(h₀ n/2)) atTop (𝓝 1) ∧ Tendsto (fun n => M n*R n/(c/d n)) atTop (𝓝 1) := by
  intro L M s g t R t₀ h₀ env
  have good := (env.and (dg.eventually_gt_atTop 0)).and (eventually_gt_atTop (0:ℕ))
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have err := inv.const_mul (2*B/c^3)
  rw [mul_zero] at err
  have penalty : Tendsto (fun n => t n*F n/d n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ err
    · filter_upwards [good] with n h
      obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,tn,_⟩,dp⟩,_⟩ := h
      exact div_nonneg tn dp.le
    · filter_upwards [good] with n h
      obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,tu,_⟩,dp⟩,_⟩ := h
      exact (div_le_div_of_nonneg_right tu dp.le).trans_eq (by dsimp only [Function.comp_apply]; ring)
  have head : Tendsto (fun n => s n/d n) atTop (𝓝 (1/c)) := by
    have h := inv.add sus
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [good] with n h
    have np : 0<(n:ℝ) := by exact_mod_cast h.2
    dsimp only [s,Function.comp_apply]; field_simp [np.ne',h.1.2.ne']; ring
  let slope n := (s n-t n*F n)*c/d n
  let av n := (s n-t n*F n/2)*c/d n
  have sl : Tendsto slope atTop (𝓝 1) := by
    convert (head.sub penalty).mul_const c using 1
    · ext n; dsimp only [slope]; ring
    · field_simp
  have avl : Tendsto av atTop (𝓝 1) := by
    convert (head.sub (penalty.div_const 2)).mul_const c using 1
    · ext n; dsimp only [av]; ring
    · field_simp
  have rr : Tendsto (fun n => R n/t₀ n) atTop (𝓝 1) := by
    have pr := ((m₂.mul sl).inv₀ (by norm_num : (1:ℝ)*1≠0))
    simp only [one_mul,inv_one] at pr
    apply pr.congr'
    filter_upwards [good] with n h
    obtain ⟨⟨⟨qp,_,_,_,_,_,_,_,_,_,_,sp,_,stat⟩,dp⟩,nz⟩ := h
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have mv : M n≠0 := by intro z; rw [z,zero_mul,zero_mul] at stat; norm_num at stat
    have mp : M₂ n≠0 := by intro z; apply mv; simp [M,z]
    change (M₂ n/(n*q n)*slope n)⁻¹=R n/t₀ n
    have nzA : M₂ n/(n*q n)*slope n≠0 := mul_ne_zero (div_ne_zero mp (mul_ne_zero np.ne' qp.ne'))
      (div_ne_zero (mul_ne_zero sp.ne' cp.ne') dp.ne')
    rw [←one_div,div_eq_iff nzA]
    calc (1:ℝ) = M n*R n*(s n-t n*F n) := stat.symm
         _ = (R n/t₀ n)*(M₂ n/(n*q n)*slope n) := by dsimp only [M,t₀,slope]; field_simp; ring
  have intercept : Tendsto (fun n => (g n*k n)/t₀ n) atTop (𝓝 0) := by
    have cap := inv.const_mul (4*B/c^2)
    rw [mul_zero] at cap
    apply squeeze_zero' _ _ cap
    · filter_upwards [good] with n h
      obtain ⟨⟨⟨qp,_,_,_,_,gn,_,kn,_⟩,dp⟩,nz⟩ := h
      exact div_nonneg (mul_nonneg gn kn) (by dsimp [t₀]; positivity)
    · filter_upwards [good] with n h
      obtain ⟨⟨⟨qp,q1,_,_,_,gn,gu,kn,ku,_⟩,dp⟩,nz⟩ := h
      have np : 0<(n:ℝ) := by exact_mod_cast nz
      have pos : 0<t₀ n := by dsimp [t₀]; positivity
      have price := div_le_div_of_nonneg_right (mul_le_mul gu ku kn (by positivity)) pos.le
      apply price.trans
      calc (2/c)*(2*(B*n/d n^4))/t₀ n = (4*B/c^2)*(d n)⁻¹*q n := by dsimp [t₀]; field_simp; ring
           _ ≤ _ := mul_le_of_le_one_right (by positivity) q1
  have leaf : Tendsto L atTop (𝓝 1) := by
    have el : Tendsto (fun n : ℕ => M₁ n/n) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ inv
      · filter_upwards [good] with n h; exact div_nonneg h.1.1.2.2.1 (Nat.cast_nonneg n)
      · filter_upwards [good] with n h
        have cnt := h.1.1.2.2.2.1
        change M₁ n/n≤(d n)⁻¹
        rw [inv_eq_one_div]
        apply (le_div_iff₀ h.1.2).mpr
        exact (show M₁ n/n*d n=M₁ n*(d n/n) by ring).le.trans cnt
    have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub el
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [good] with n h
    have np : 0<(n:ℝ) := by exact_mod_cast h.2
    dsimp [L]; field_simp
  have eq := good.mono (fun n h => by
    obtain ⟨⟨⟨qp,_,_,_,lp,_,_,_,_,tn,_,sp,zero,stat⟩,dp⟩,nz⟩ := h
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    exact stationary_center_ratios (n:=(n:ℝ)) np cp dp qp lp sp (sub_pos.mpr ((half_le_self tn).trans_lt (sub_pos.mp sp))) zero stat)
  have both := center_ratio_limits rr intercept avl sl leaf (eq.mono fun _ h => h.1) (eq.mono fun _ h => h.2)
  refine ⟨rr,both.1,both.2,?_⟩
  have slinv := sl.inv₀ (by norm_num : (1:ℝ)≠0)
  rw [inv_one] at slinv
  apply slinv.congr'
  filter_upwards [good] with n h
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,sp,_,stat⟩,dp⟩,_⟩ := h
  have nonzero : slope n≠0 := div_ne_zero (mul_ne_zero sp.ne' cp.ne') dp.ne'
  rw [←one_div,div_eq_iff nonzero]
  calc (1:ℝ) = M n*R n*(s n-t n*F n) := stat.symm
       _ = M n*R n/(c/d n)*slope n := by dsimp only [slope]; field_simp; ring

end GTAll.Quenched
