import GTAll.SignedArrivalGrid
import GTAll.PathTheorem
namespace GTAll.Path
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical

theorem signed_arrivals_continuum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u v : ℝ} (uv : u≤v)
    (T : ι → Ω → ℝ) (tm : ∀ i,Measurable (T i)) (ind : iIndepFun T P) (z : ι → ℝ) :
    let G (t : Time u v) (w : Ω) := ∑ i,if u<T i w ∧ T i w≤t then z i else 0
    let M (w : Ω) := ⨆ t : Time u v,|G t w-∫ y,G t y ∂P|
    Measurable M ∧ Integrable (fun w => M w^2) P ∧
      (∫ w,M w^2 ∂P)≤16*∑ i,(z i)^2*P.real {w | u<T i w ∧ T i w≤v} := by
  intro G M
  let A := ∑ i,|z i|
  let C := fun w t => G t w-∫ y,G t y ∂P
  have gm (t) : Measurable (G t) := Finset.measurable_sum _ (fun i _ => Measurable.ite
    ((measurableSet_lt measurable_const (tm i)).inter (measurableSet_le (tm i) measurable_const)) measurable_const measurable_const)
  have gb (t w) : |G t w|≤A := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun i _ => by split_ifs <;> simp)
  have cb (w t) : |C w t|≤A+A := by
    apply (abs_sub _ _).trans
    apply add_le_add (gb t w)
    apply abs_integral_le_integral_abs.trans
    exact (integral_mono_of_nonneg (μ:=P) (.of_forall fun _ => abs_nonneg _) (integrable_const A)
      (.of_forall fun y => gb t y)).trans_eq (by simp)
  have seq (w) (t : Time u v) (s : ℕ → Time u v) (lim : Tendsto s atTop (𝓝[Ici t] t)) :
      Tendsto (fun n => C w (s n)) atTop (𝓝 (C w t)) := by
    have sc (y) : Tendsto (fun n => G (s n) y) atTop (𝓝 (G t y)) := by
      apply tendsto_finset_sum
      intro i _
      apply tendsto_const_nhds.congr'
      have ge := (tendsto_nhdsWithin_iff.mp lim).2
      by_cases hit : T i y≤t
      · filter_upwards [ge] with n hn
        simp [hit,show T i y≤s n from hit.trans hn]
      · have above : (t:ℝ)<T i y := lt_of_not_ge hit
        have conv := continuous_subtype_val.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp lim).1
        filter_upwards [conv.eventually (gt_mem_nhds above)] with n hn
        change (s n:ℝ)<T i y at hn
        simp [hit,not_le.mpr hn]
    exact (sc w).sub (tendsto_integral_of_dominated_convergence (fun _ => A)
      (fun n => (gm (s n)).aestronglyMeasurable) (integrable_const A)
      (fun n => .of_forall fun y => (Real.norm_eq_abs _).symm ▸ gb (s n) y) (.of_forall sc))
  let D := fun n w => running (fun k => C w (mesh uv n k)) (n+1)
  have conv (w) : Tendsto (fun n => D n w) atTop (𝓝 (M w)) :=
    mesh_sup uv _ ⟨A+A,by rintro _ ⟨t,rfl⟩;exact cb w t⟩ (seq w)
  have dm n : Measurable (D n) := measurable_running _ (fun k => (gm _).sub measurable_const) _
  have mm := measurable_of_tendsto_metrizable dm (tendsto_pi_nhds.mpr conv)
  have db n w : (D n w)^2≤(A+A)^2 := by
    obtain ⟨k,_,eq⟩ := running_attained (fun k => C w (mesh uv n k)) (n+1)
    exact pow_le_pow_left₀ (running_nonneg _ _) (eq.trans_le (cb w _)) 2
  have lim := tendsto_integral_of_dominated_convergence (μ:=P) (fun _ => (A+A)^2)
    (fun n => ((dm n).pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun w => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (D n w))] using db n w)
    (.of_forall fun w => (conv w).pow 2)
  refine ⟨mm,(integrable_const ((A+A)^2)).mono' ((mm.pow_const 2).aestronglyMeasurable) ?_,?_⟩
  · exact .of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact le_of_tendsto' ((conv w).pow 2) (fun n => db n w)
  · apply le_of_tendsto' lim
    intro n
    have est := signed_arrivals (fun k => (mesh uv n k:ℝ))
      (u:=u) (by simp only [mesh_zero,start]) (fun _ _ h => mesh_mono uv n h) T tm ind z (n+1)
    simpa only [D,C,G,mesh_last,finish] using est
end GTAll.Path
