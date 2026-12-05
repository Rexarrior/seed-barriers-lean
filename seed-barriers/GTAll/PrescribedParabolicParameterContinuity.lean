import GTAll.PrescribedGlobalAttainment
namespace GTAll.Prescribed
open Set Real Filter Topology

/-- The global minimum of a single continuous subquadratic path varies
continuously in both the starting height and the linear drift. The
lower estimate interpolates between the minima at slopes ℓ and ℓ+1.
The upper estimate uses one minimizing time at ℓ. -/
theorem global_parabolic_parameter_limit (f : ℝ → ℝ) (ct : ContinuousOn f (Ici 0))
    (growth : Tendsto (fun t => f t/t^2) atTop (𝓝 0))
    (x ℓ : ℝ) (y b : ℕ → ℝ) (height : Tendsto y atTop (𝓝 x)) (slope : Tendsto b atTop (𝓝 ℓ)) :
    Tendsto (fun n => sInf ((fun t : ℝ => y n+f t-b n*t+t^2/2) '' Ici 0)) atTop
      (𝓝 (sInf ((fun t : ℝ => x+f t-ℓ*t+t^2/2) '' Ici 0))) := by
  let g (a l t : ℝ) := a+f t-l*t+t^2/2
  let m (a l : ℝ) := sInf ((g a l) '' Ici 0)
  have least (a l : ℝ) : ∃ u : ℝ,0≤u ∧ m a l=g a l u ∧ ∀ t,0≤t → m a l≤g a l t := by
    obtain ⟨_,u,hu,minim,equal,_⟩ := global_parabolic_minimum_attained f a l ct growth
    exact ⟨u,hu.1,equal,fun t ht => equal.trans_le (minim t ht)⟩
  obtain ⟨u,un,eq,best⟩ := least x ℓ
  obtain ⟨_,_,_,far⟩ := least x (ℓ+1)
  let e n := |b n-ℓ|
  have ez : Tendsto e atTop (𝓝 0) := by simpa only [e,sub_self,abs_zero] using (slope.sub_const ℓ).abs
  let lo n := (y n-x)+(1-e n)*m x ℓ+e n*m x (ℓ+1)
  let hi n := y n-x+m x ℓ+e n*u
  have llim : Tendsto lo atTop (𝓝 (m x ℓ)) := by
    simpa only [lo,sub_self,sub_zero,one_mul,zero_mul,zero_add,add_zero] using
      (((height.sub_const x).add (((tendsto_const_nhds (x:=1)).sub ez).mul_const (m x ℓ))).add (ez.mul_const (m x (ℓ+1))))
  have ulim : Tendsto hi atTop (𝓝 (m x ℓ)) := by
    simpa only [hi,sub_self,zero_add,zero_mul,add_zero] using (((height.sub_const x).add_const (m x ℓ)).add (ez.mul_const u))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' llim ulim
  · filter_upwards [ez.eventually (gt_mem_nhds zero_lt_one)] with n small
    obtain ⟨s,hs,atMin,_⟩ := least (y n) (b n)
    change lo n≤m (y n) (b n)
    rw [atMin]
    have p := mul_le_mul_of_nonneg_left (best s hs) (sub_nonneg.mpr small.le)
    have q := mul_le_mul_of_nonneg_left (far s hs) (abs_nonneg (b n-ℓ))
    have r := mul_le_mul_of_nonneg_right (le_abs_self (b n-ℓ)) hs
    change (y n-x)+(1-e n)*m x ℓ+e n*m x (ℓ+1)≤g (y n) (b n) s
    dsimp only [g] at p q ⊢
    change (b n-ℓ)*s≤e n*s at r
    change e n*m x (ℓ+1)≤e n*(x+f s-(ℓ+1)*s+s^2/2) at q
    linarith only [p,q,r]
  · apply Eventually.of_forall
    intro n
    obtain ⟨_,_,_,lower⟩ := least (y n) (b n)
    apply (lower u un).trans
    have h := mul_le_mul_of_nonneg_right (neg_abs_le (b n-ℓ)) un
    change -(e n)*u≤(b n-ℓ)*u at h
    dsimp only [hi]
    rw [eq]
    dsimp only [g]
    linarith only [h]
end GTAll.Prescribed
