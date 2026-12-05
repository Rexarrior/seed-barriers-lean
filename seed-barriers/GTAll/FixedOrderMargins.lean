import GTAll.FixedOrder

namespace GTAll.FixedOrder
open Set Filter
open scoped Topology

/-- Relative seeds may also be set using the leading approximation to the
    barrier height, before the exact maximizer is known. -/
theorem leading_seed_margins {ι : Type*} {l : Filter ι} (k : ℕ) (T : ℝ) (hT : 1 < T)
    (b f : ι → ℝ) (F : ι → ℝ → ℝ) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (data : ∀ᶠ n in l, PaperData k T (b n) (f n) (F n))
    (limit : Tendsto (fun n => radius k (b n) (f n) + epsilon k T (b n) (f n) (F n)) l (𝓝 0)) :
    ∀ᶠ n in l, let r := radius k (b n) (f n)
      let A := heightFrac k*b n*r
      ∃ s, Conclusion k T r (epsilon k T (b n) (f n) (F n)) (b n) (2*errorConst k T) (F n) s ∧
        (∀ a ≥ (1+γ)*A, ∀ z ∈ Icc 0 (T*r), γ*(b n*r)/16 ≤ drift (F n) a z) ∧
        (∀ a ≤ (1-γ)*A, drift (F n) a s ≤ -(γ*(b n*r)/16)) := by
  have ht : Tendsto (fun n => 2*errorConst k T*(radius k (b n) (f n) +
      epsilon k T (b n) (f n) (F n))) l (𝓝 0) := by
    simpa only [mul_zero] using limit.const_mul (2*errorConst k T)
  filter_upwards [fixed_order k T hT b f F data limit,data,ht.eventually_lt_const
    (show (0:ℝ) < γ/4 by positivity)] with n hp hd hsmall
  obtain ⟨s,hs⟩ := hp
  let r := radius k (b n) (f n)
  let A := heightFrac k*b n*r
  have hr := (radius_spec k hd.b_pos hd.f_pos).1
  have qpos : 0 < heightFrac k := by unfold heightFrac; positivity
  have hA : 0 < A := mul_pos (mul_pos qpos hd.b_pos) hr
  have bounds : |barrier (F n) s/A-1| ≤ γ/4 := hs.height.trans hsmall.le
  have up : barrier (F n) s ≤ (1+γ/4)*A := (div_le_iff₀ hA).mp (by linarith [(abs_le.mp bounds).2])
  have lo : (1-γ/4)*A ≤ barrier (F n) s := (le_div_iff₀ hA).mp (by linarith [(abs_le.mp bounds).1])
  have eγ : 0 ≤ γ*(1-γ) := mul_nonneg hγ.le (sub_nonneg.mpr hγ1.le)
  refine ⟨s,hs,?_,?_⟩
  · intro a ha z hz
    change (1+γ)*A ≤ a at ha
    have cmp := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ 1+γ/2)
    have ha' : (1+γ/2)*barrier (F n) s ≤ a := by
      linarith only [ha,cmp,mul_nonneg eγ hA.le,mul_nonneg hγ.le hA.le]
    have h := hs.upper_margin (γ/2) (by positivity) a ha' z hz
    linarith only [h]
  · intro a ha
    change a ≤ (1-γ)*A at ha
    have cmp := mul_le_mul_of_nonneg_left lo (show 0 ≤ 1-γ/2 by linarith)
    have ha' : a ≤ (1-γ/2)*barrier (F n) s := by
      linarith only [ha,cmp,mul_nonneg (sq_nonneg γ) hA.le,mul_nonneg hγ.le hA.le]
    have h := hs.lower_margin (γ/2) (by positivity) a ha'
    linarith only [h]

end GTAll.FixedOrder
