import GTAll.DeadlineStationaryCurve
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

namespace GTAll.Quenched
open Set

/-- The exact zero-minimum definition following eq:qc-retained on the real interval. -/
def RetainedCenter (L M s γ t H k F : ℝ) : Prop :=
  0≤k ∧ F∈Icc 0 H ∧ retainedQueue (L*k) M s (γ*k) t F=0 ∧
    ∀ h∈Icc 0 H, 0≤retainedQueue (L*k) M s (γ*k) t h

/-- The continuous minimum on the closed rank interval crosses zero for some
nonnegative budget at most H/L. This establishes existence without a supplied
center, a stationary rank, or a root of the quartic. -/
theorem retained_center_exists {L M s γ t H : ℝ} (lp : 0<L) (Mp : 0≤M) (Hp : 0≤H) :
    ∃ k F, k≤H/L ∧ RetainedCenter L M s γ t H k F := by
  let f (k h : ℝ) := retainedQueue (L*k) M s (γ*k) t h
  let m (k : ℝ) := sInf (f k '' Icc 0 H)
  have c : Continuous (Function.uncurry f) := by
    dsimp [f,Function.uncurry,retainedQueue,retainedMass]
    fun_prop
  have mc : Continuous m := isCompact_Icc.continuous_sInf c
  have attain (k : ℝ) : ∃ x∈Icc 0 H, m k=f k x ∧ ∀ y∈Icc 0 H, f k x≤f k y :=
    isCompact_Icc.exists_sInf_image_eq_and_le ⟨0,left_mem_Icc.mpr Hp⟩
      ((c.comp (continuous_const.prodMk continuous_id)).continuousOn : ContinuousOn (f k) _)
  obtain ⟨a,_,ha,al⟩ := attain 0
  obtain ⟨b,hb,he,_⟩ := attain (H/L)
  have bot : m 0≤0 := by
    rw [ha]
    exact (al 0 (left_mem_Icc.mpr Hp)).trans_eq (by simp [f,retainedQueue,retainedMass])
  have top : 0≤m (H/L) := by
    rw [he]
    dsimp only [f,retainedQueue]
    rw [show L*(H/L)=H by field_simp]
    linarith only [hb.2, mul_nonneg Mp (sq_nonneg (retainedMass s (γ*(H/L)) t b))]
  obtain ⟨k,hk,z⟩ := intermediate_value_Icc (div_nonneg Hp lp.le) mc.continuousOn
    (show (0:ℝ)∈Icc _ _ from ⟨bot,top⟩)
  obtain ⟨F,hF,val,allF⟩ := attain k
  exact ⟨k,F,hk.2,hk.1,hF,val.symm.trans z,fun h hh => (val.symm.trans z).ge.trans (allF h hh)⟩

/-- The budget is unique on the manuscript's increasing-mass interval,
including across distinct minimizing ranks. -/
theorem retained_center_budget_unique {L M s γ t H k j F G : ℝ}
    (lp : 0<L) (Mp : 0≤M) (sp : 0≤s) (γp : 0≤γ) (tp : 0≤t) (early : t*H≤s)
    (a : RetainedCenter L M s γ t H k F) (b : RetainedCenter L M s γ t H j G) : k=j := by
  have strict (h : ℝ) (hh : h∈Icc 0 H) {x y : ℝ} (xp : 0≤x) (xy : x<y) :
      retainedQueue (L*x) M s (γ*x) t h < retainedQueue (L*y) M s (γ*y) t h := by
    have lin := (mul_le_mul_of_nonneg_left hh.2 tp).trans early
    have nonneg : 0≤retainedMass s (γ*x) t h := by
      dsimp only [retainedMass]
      nlinarith only [mul_le_mul_of_nonneg_right lin hh.1,mul_nonneg sp hh.1,mul_nonneg γp xp]
    have cmp : retainedMass s (γ*x) t h ≤ retainedMass s (γ*y) t h := by
      dsimp only [retainedMass]
      linarith only [mul_le_mul_of_nonneg_left xy.le γp]
    have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg cmp 2) Mp
    dsimp only [retainedQueue]
    linarith only [mul_lt_mul_of_pos_left xy lp,sq]
  rcases lt_trichotomy k j with lt | eq | gt
  · exact False.elim (by linarith only [a.2.2.2 G b.2.1,b.2.2.1,strict G b.2.1 a.1 lt])
  · exact eq
  · exact False.elim (by linarith only [b.2.2.2 F a.2.1,a.2.2.1,strict F a.2.1 b.1 gt])
end GTAll.Quenched
