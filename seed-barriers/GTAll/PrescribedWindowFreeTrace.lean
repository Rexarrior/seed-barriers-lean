import GTAll.PrescribedWindowFreeTail
import GTAll.PathTheorem

namespace GTAll.ClockMargins
open MeasureTheory Set Filter Topology GTAll.ClockQueue GTAll.Path

private theorem measured_rings {N : ℕ} (p : List (Fin N × Fin N)) (u : (Fin N → ℝ) → ℝ)
    (hu : Measurable u) : Measurable (fun w => ringsBy w p (u w)) := by
  induction p with
  | nil => exact measurable_const
  | cons e p ih =>
    have eq : (fun w => ringsBy w (e::p) (u w)) = fun w =>
      if w e.2≤u w then ringsBy w p (u w)+1 else ringsBy w p (u w) := by
      funext w; by_cases b : w e.2≤u w <;> simp [ringsBy,b]
    rw [eq]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply _) hu) (ih.add measurable_const) ih

noncomputable def traceFreeValue {N : ℕ} (M : ℝ) (w : Fin N → ℝ)
    (p : List (Fin N × Fin N)) (u : ℝ) := M-1-2*(ringsBy w p u:ℝ)-M*Real.exp (-2*u)

theorem trace_free_bound {N : ℕ} {M : ℝ} (mn : 0≤M) (w : Fin N → ℝ)
    (p : List (Fin N × Fin N)) {u : ℝ} (un : 0≤u) :
    |traceFreeValue M w p u|≤2*M+2*p.length+1 := by
  have kj : (ringsBy w p u:ℝ)≤p.length := by exact_mod_cast List.length_filter_le _ _
  have ex := Real.exp_le_one_iff.mpr (by linarith : -2*u≤0)
  have en := Real.exp_pos (-2*u)
  have size := mul_le_mul_of_nonneg_left ex mn
  unfold traceFreeValue
  apply abs_le.mpr
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ringsBy w p u),Nat.cast_nonneg (α:=ℝ) p.length,
    mul_nonneg mn en.le]

/-- A measurable clock functional for the whole real-time interval, including
an atom at the random stopping endpoint. This statement allows zero and negative
endpoints off the support of the exponential clocks. -/
theorem stopped_trace_measurable {N : ℕ} {M : ℝ} (mn : 0≤M) (p : List (Fin N × Fin N))
    (T : (Fin N → ℝ) → ℝ) (mt : Measurable T) :
    Measurable (fun w => sSup ((fun u => |traceFreeValue M w p u|) '' Icc 0 (T w))) := by
  let a (w : Fin N → ℝ) := max 0 (T w)
  have ma : Measurable a := measurable_const.max mt
  have an w : 0≤a w := le_max_left _ _
  let F (w : Fin N → ℝ) (t : Time 0 1) := traceFreeValue M w p (a w*t.val)
  have meas (t : Time 0 1) : Measurable (fun w => F w t) := by
    have mtm : Measurable (fun w => a w*t.val) := ma.mul_const _
    exact ((measurable_const.sub (((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (measured_rings p _ mtm)).const_mul 2))).sub
      ((Real.measurable_exp.comp (mtm.const_mul (-2))).const_mul M)
  have bd w : BddAbove (range (fun t => |F w t|)) := by
    refine ⟨2*M+2*p.length+1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact trace_free_bound mn _ _ (mul_nonneg (an w) t.property.1)
  have seq (w : Fin N → ℝ) (t : Time 0 1) (v : ℕ → Time 0 1)
      (hv : Tendsto v atTop (𝓝[Ici t] t)) : Tendsto (fun n => F w (v n)) atTop (𝓝 (F w t)) := by
    have tv : Tendsto (fun n => a w*(v n).val) atTop (𝓝 (a w*t.val)) :=
      tendsto_const_nhds.mul (continuous_subtype_val.continuousAt.tendsto.comp (hv.mono_right nhdsWithin_le_nhds))
    have bit (i : Fin N) : ∀ᶠ n in atTop,(w i≤a w*(v n).val ↔ w i≤a w*t.val) := by
      by_cases hit : w i≤a w*t.val
      · filter_upwards [hv.eventually self_mem_nhdsWithin] with n after
        exact iff_of_true (hit.trans (mul_le_mul_of_nonneg_left (show t.val≤(v n).val from after) (an w))) hit
      · filter_upwards [tv.eventually (gt_mem_nhds (lt_of_not_ge hit))] with n before
        exact iff_of_false (not_le.mpr before) hit
    have stable : ∀ᶠ n in atTop,ringsBy w p (a w*(v n).val)=ringsBy w p (a w*t.val) := by
      filter_upwards [Filter.eventually_all.mpr bit] with n all
      unfold ringsBy
      congr 1
      apply List.filter_congr
      intro e _
      simp only [all e.2]
    have limit : Tendsto (fun n => (ringsBy w p (a w*(v n).val):ℝ)) atTop (𝓝 (ringsBy w p (a w*t.val):ℝ)) :=
      tendsto_const_nhds.congr' (stable.mono (fun n h => congrArg (fun j : ℕ => (j:ℝ)) h.symm))
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul limit)).sub
      (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul tv)))
  let zeroOne : (0:ℝ)≤1 := zero_le_one
  let H (n : ℕ) (w : Fin N → ℝ) := running (fun k => F w (mesh zeroOne n k)) (n+1)
  have hm (n : ℕ) : Measurable (H n) := measurable_running _ (fun _ => meas _) _
  have lim w : Tendsto (fun n => H n w) atTop (𝓝 (⨆ t,|F w t|)) := mesh_sup zeroOne _ (bd w) (seq w)
  have supm := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr lim)
  suffices eq : (fun w => if 0≤T w then ⨆ t,|F w t| else 0) =
      (fun w => sSup ((fun u => |traceFreeValue M w p u|) '' Icc 0 (T w))) by
    rw [←eq]; exact Measurable.ite (measurableSet_le measurable_const mt) supm measurable_const
  funext w
  by_cases non : 0≤T w
  · rw [if_pos non]
    have eq : range (fun t : Time 0 1 => |F w t|)=(fun u => |traceFreeValue M w p u|) '' Icc 0 (T w) := by
      have same : a w=T w := max_eq_right non
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨a w*t.val,⟨mul_nonneg (an w) t.property.1,(mul_le_of_le_one_right (an w) t.property.2).trans_eq same⟩,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        rcases non.eq_or_lt with z|pos
        · have uz : u=0 := by linarith [hu.1,hu.2]
          exact ⟨start zeroOne,by simp [F,GTAll.Path.start,uz]⟩
        · have h : u/T w∈Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 pos.le,(div_le_one pos).mpr hu.2⟩
          exact ⟨⟨_,h⟩,by dsimp [F]; rw [same,show T w*(u/T w)=u by field_simp]⟩
    exact congrArg sSup eq
  · simp [non,Icc_eq_empty_of_lt (lt_of_not_ge non)]

end GTAll.ClockMargins
