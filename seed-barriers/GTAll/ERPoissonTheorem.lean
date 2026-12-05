import GTAll.ERTrialBounds

namespace GTAll.ERCenter

open Set Filter

noncomputable def physicalHeight (d : ℝ) (g : ℕ → ℝ) :=
  barrier (fun z => response g (d*z))

structure PhysicalPeak (c L d : ℝ) (g : ℕ → ℝ) (z U V : ℝ) : Prop where
  interior : z∈Ioo 0 (L/d^3)
  maximum : ∀ y∈Icc 0 (L/d^3),y≠z → physicalHeight d g y<physicalHeight d g z
  location : |z-prediction c (s g) (third g) d|≤U/d^7
  height : |physicalHeight d g z-expansion c (s g) (third g) (fourth g) d|≤V/d^9
  loss : ∀ y∈Icc 0 (L/d^3), |physicalHeight d g y-physicalHeight d g z|≤16*d^2*(y-z)^2
  responseBound : ∀ y∈Icc 0 (L/d^3),response g (d*y)∈Icc 0 (1/2)

theorem poisson_expansion (c q L : ℝ) (hc : 0<c) (hq : 0<q) (large : 1+16*c/q<L) :
    ∃ U V : ℝ,0<U ∧ 0<V ∧ ∀ᶠ d : ℝ in atTop,∀ g : ℕ → ℝ,ThresholdLaw c q d g →
      ∃ z,PhysicalPeak c L d g z U V := by
  have Lp : 0<L := by linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<16) hc) hq]
  obtain ⟨E,e1,trial⟩ := trial_bounds c q L hc hq large
  let U := 8*E/q
  have ep : 0<E := by linarith
  have up : 0<U := by dsimp [U]; positivity
  refine ⟨U,16*U^2+2*E,up,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),trial,intensity_geometry c q L hc hq Lp] with d d1 cand geom
  intro g law
  have dp : 0<d := by linarith
  let v := 1/d
  let b := prediction c (s g) (third g) d
  let t := d*b
  have vp : 0<v := one_div_pos.mpr dp
  have v1 : v≤1 := (div_le_one dp).mpr d1
  obtain ⟨x,peak⟩ := poisson_peak hc hq large dp law (geom g law)
  let z := x/d
  have dz : d*z=x := by dsimp [z]; field_simp
  have boundEq : d*(L/d^3)=L*v^2 := by dsimp [v]; field_simp; ring
  have mem {y : ℝ} (hy : y∈Icc 0 (L/d^3)) : d*y∈Icc 0 (L*v^2) :=
    ⟨mul_nonneg dp.le hy.1,boundEq ▸ mul_le_mul_of_nonneg_left hy.2 dp.le⟩
  have phys (y : ℝ) : physicalHeight d g y=seedHeight v g (d*y) := by
    have e : v*(d*y)=y := by dsimp [v]; field_simp
    simp only [physicalHeight,barrier,seedHeight,e]
  have hz : z∈Ioo 0 (L/d^3) := ⟨div_pos peak.interior.1 dp,by
    apply lt_of_mul_lt_mul_left (a:=d) _ dp.le
    rw [dz,boundEq]; exact peak.interior.2⟩
  obtain ⟨tm,js,hs⟩ := cand g law
  change t∈Icc 0 (L*v^2) at tm
  change |numerator v g t|≤E*v^6 at js
  change |seedHeight v g t-expansion c (s g) (third g) (fourth g) d|≤2*E*v^9 at hs
  have delta : |t-x|≤U*v^6 := by
    have estimate := (peak.residual t tm).trans js
    have u : q/8*U=E := by dsimp [U]; field_simp; ring
    apply le_of_mul_le_mul_left (a:=q/8) _ (by positivity)
    rwa [← mul_assoc,u]
  refine ⟨z,hz,?_,?_,?_,?_,fun y hy => (geom g law).den _ (mem hy)⟩
  · intro y hy ne
    rw [phys,phys,dz]
    apply peak.maximum _ (mem hy)
    exact fun e => ne (mul_left_cancel₀ dp.ne' (e.trans dz.symm))
  · have e : z-b=(x-t)/d := by dsimp [z,t]; field_simp
    change |z-b|≤_
    rw [e,abs_div,abs_of_pos dp,abs_sub_comm]
    convert div_le_div_of_nonneg_right delta dp.le using 1
    dsimp [v]; ring
  · rw [phys,dz]
    have lo := peak.loss _ tm
    rw [abs_sub_comm] at lo
    have sq := pow_le_pow_left₀ (abs_nonneg _) delta 2
    rw [sq_abs] at sq
    have powbd : v^12 ≤ v^9 := pow_le_pow_of_le_one vp.le v1 (by decide)
    have lu : 16*(t-x)^2≤16*U^2*v^9 := by
      nlinarith only [sq,mul_le_mul_of_nonneg_left powbd (sq_nonneg U)]
    have total := (abs_sub_le (seedHeight v g x) (seedHeight v g t)
      (expansion c (s g) (third g) (fourth g) d)).trans (add_le_add (lo.trans lu) hs)
    convert total using 1; dsimp [v]; ring
  · intro y hy
    rw [phys,phys,dz]
    convert peak.loss _ (mem hy) using 1
    rw [← dz]; ring

end GTAll.ERCenter
