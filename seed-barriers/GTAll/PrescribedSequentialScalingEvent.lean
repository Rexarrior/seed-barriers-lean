import GTAll.PrescribedBrownianScalingOnCoordinates
import GTAll.PrescribedSequentialPenalizedCDF
namespace GTAll.Prescribed
open Set Finset Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Path

private theorem positive_inf_iff_margin (f : ℝ → ℝ) :
    0<sInf (f '' Ici 0) ↔ ∃ b>0,∀ r,0≤r → b≤f r := by
  constructor
  · intro pos
    have bd : BddBelow (f '' Ici 0) := by
      by_contra no
      exact (ne_of_gt pos) (Real.sInf_of_not_bddBelow no)
    exact ⟨_,pos,fun r hr => csInf_le bd ⟨r,hr,rfl⟩⟩
  · rintro ⟨b,bp,lower⟩
    exact bp.trans_le (le_csInf (nonempty_Ici.image f) (by rintro _ ⟨r,hr,rfl⟩; exact lower _ hr))

/-- Exact Brownian scaling of a half-line persistence event, at the
paper's shifted starting height. No approximation or truncation of the
time interval is used. -/
theorem original_sequential_scaling_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun r => B r ω) (Ici 0) ∧ Tendsto (fun r : ℝ => B r ω/r^2) atTop (𝓝 0))
    (law : ∀ (m : ℕ) (v : Fin m → NNReal),
      P.map (fun ω (i : Fin m) => B (∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)) ω)=
      (Measure.pi (fun k => gaussianReal 0 (v k))).map
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0))) (l t : ℝ)
    (lp : 0<l) (xp : 0<l^2/2+t*sqrt l) :
    parabolicSurvival P B (l^2/2+t*sqrt l) l=
      P.real {ω | -t<sInf ((fun r => B r ω+l^(3/2:ℝ)*(r-1)^2/2) '' Ici 0)} := by
  let a := sqrt l
  have ap : 0<a := sqrt_pos.mpr lp
  have sq : a^2=l := sq_sqrt lp.le
  let h := l^(3/2:ℝ)
  have hp : 0<h := rpow_pos_of_pos lp _
  have scale : a*h=l^2 := by
    dsimp only [a,h]
    rw [sqrt_eq_rpow,←rpow_add lp]
    norm_num
  let X (ω : Ω) (s : NNReal) := a⁻¹*B (l*s) ω
  let Y (ω : Ω) (s : NNReal) := B s ω
  have xm : Measurable X := measurable_pi_lambda _ (fun _ => (bm _).const_mul _)
  have ym : Measurable Y := measurable_pi_lambda _ (fun _ => bm _)
  have same : P.map X=P.map Y := by
    have e := original_brownian_scaling_law P B bm law (⟨a,ap.le⟩ : NNReal) (show 0<(⟨a,ap.le⟩ : NNReal) from ap)
    simpa only [NNReal.coe_mk,sq] using e
  let time (q : ℕ×ℕ×ℕ) : NNReal := (cutSampleTime 0 q).toNNReal
  have tnon (q : ℕ×ℕ×ℕ) : 0≤cutSampleTime 0 q := (mesh
    (le_add_of_nonneg_right (Nat.cast_nonneg q.1) : (0:ℝ)≤0+q.1) q.2.1 q.2.2).property.1
  have timeEq (q) : (time q:ℝ)=cutSampleTime 0 q := Real.coe_toNNReal _ (tnon q)
  let E := {f : NNReal → ℝ | 0<⨅ q : ℕ×ℕ×ℕ,t+f (time q)+h*(cutSampleTime 0 q-1)^2/2}
  have em : MeasurableSet E := measurableSet_lt measurable_const (Measurable.iInf fun q =>
    ((measurable_pi_apply (X := fun _ : NNReal => ℝ) (time q)).const_add t).add_const (h*(cutSampleTime 0 q-1)^2/2))
  let g (ω : Ω) (s : ℝ) := l^2/2+t*a+B s ω-l*s+s^2/2
  let f (ω : Ω) (s : ℝ) := t+a⁻¹*B (l*s) ω+h*(s-1)^2/2
  have changeTime (ω s) : g ω (l*s)=a*f ω s := by
    dsimp only [g,f]
    rw [show a*(t+a⁻¹*B (l*s) ω+h*(s-1)^2/2)=a*t+B (l*s) ω+(a*h)*(s-1)^2/2 by field_simp [ap.ne']; ring,scale]
    ring
  have eq₁ : {ω | 0<sInf (g ω '' Ici 0)}=ᵐ[P] X ⁻¹' E := by
    filter_upwards [paths] with ω path
    have cont : ContinuousOn (f ω) (Ici 0) := (continuousOn_const.add (continuousOn_const.mul
      (path.1.comp (continuous_const.mul continuous_id).continuousOn (fun s hs => mul_nonneg lp.le hs)))).add
      ((continuous_const.mul ((continuous_id.sub (continuous_const (y:=(1:ℝ)))).pow 2)).div_const 2).continuousOn
    have vals (q : ℕ×ℕ×ℕ) : f ω (cutSampleTime 0 q)=t+X ω (time q)+h*(cutSampleTime 0 q-1)^2/2 := by simp only [f,X,timeEq]
    have meshVal := halfline_infimum_from_original_mesh (f ω) cont
    simp_rw [vals] at meshVal
    apply propext
    change 0<sInf (g ω '' Ici 0) ↔ 0<⨅ q : ℕ×ℕ×ℕ,t+X ω (time q)+h*(cutSampleTime 0 q-1)^2/2
    rw [←meshVal,positive_inf_iff_margin,positive_inf_iff_margin]
    constructor
    · rintro ⟨b,bp,hb⟩
      refine ⟨b/a,div_pos bp ap,fun s hs => (div_le_iff₀ ap).mpr ?_⟩
      simpa only [changeTime,mul_comm a (f ω s)] using hb (l*s) (mul_nonneg lp.le hs)
    · rintro ⟨b,bp,hb⟩
      refine ⟨a*b,mul_pos ap bp,fun s hs => ?_⟩
      have e := mul_le_mul_of_nonneg_left (hb (s/l) (div_nonneg hs lp.le)) ap.le
      rwa [←changeTime,mul_div_cancel₀ _ lp.ne'] at e
  let F (ω : Ω) (s : ℝ) := B s ω+h*(s-1)^2/2
  have eq₂ : Y ⁻¹' E=ᵐ[P] {ω | -t<sInf (F ω '' Ici 0)} := by
    filter_upwards [paths] with ω path
    have growth : Tendsto (fun s : ℝ => (B s ω/h)/s^2) atTop (𝓝 0) := by
      simpa only [zero_div,div_right_comm] using path.2.div_const h
    obtain ⟨_,u,hu,best,_,_⟩ := global_parabolic_minimum_attained (fun s => B s ω/h) (1/2) 1 (path.1.div_const h) growth
    have ident (s) : h*((1/2:ℝ)+B s ω/h-1*s+s^2/2)=F ω s := by
      dsimp only [F]; field_simp [hp.ne']; ring
    have least : IsLeast (F ω '' Ici 0) (F ω u) := ⟨⟨u,hu.1,rfl⟩,by
      rintro _ ⟨s,hs,rfl⟩
      simpa only [ident] using mul_le_mul_of_nonneg_left (best s hs) hp.le⟩
    have cc : ContinuousOn (fun s => t+F ω s) (Ici 0) := continuousOn_const.add
      (path.1.add ((continuous_const.mul ((continuous_id.sub (continuous_const (y:=(1:ℝ)))).pow 2)).div_const 2).continuousOn)
    have vals (q : ℕ×ℕ×ℕ) : t+F ω (cutSampleTime 0 q)=t+Y ω (time q)+h*(cutSampleTime 0 q-1)^2/2 := by
      simp only [F,Y,timeEq]; ring
    have meshVal := halfline_infimum_from_original_mesh _ cc
    simp_rw [vals] at meshVal
    have shifted : IsLeast ((fun s => t+F ω s) '' Ici 0) (t+F ω u) := ⟨⟨u,hu.1,rfl⟩,by
      rintro _ ⟨s,hs,rfl⟩; exact add_le_add_left (least.2 ⟨s,hs,rfl⟩) _⟩
    apply propext
    change (0<⨅ q : ℕ×ℕ×ℕ,t+Y ω (time q)+h*(cutSampleTime 0 q-1)^2/2) ↔ -t<sInf (F ω '' Ici 0)
    rw [←meshVal,shifted.csInf_eq,least.csInf_eq]; constructor <;> intro h <;> linarith
  rw [parabolicSurvival,if_pos xp]
  change P.real {ω | 0<sInf (g ω '' Ici 0)}=P.real {ω | -t<sInf (F ω '' Ici 0)}
  rw [measureReal_congr eq₁,←measureReal_congr eq₂,←map_measureReal_apply xm em,←map_measureReal_apply ym em,same]
end GTAll.Prescribed
