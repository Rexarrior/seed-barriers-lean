import GTAll.BrownianDriftFutureHit
namespace GTAll.Prescribed
open Set MeasureTheory ProbabilityTheory Real

/-- The future price in the terminal-window proof, on the original Brownian path at R. -/
theorem printed_brownian_future_drift_hit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (paths : ∀ᵐ w ∂P,ContinuousOn (fun t => B t w) (Ici 0))
    (gauss : ∀ T,0<T → ∀ s∈Icc 0 T,P.map (fun w => B T w-B s w)=gaussianReal 0 (T-s).toNNReal)
    (future : ∀ T,0<T → ∀ s∈Icc 0 T,∀ (I : Type) [Fintype I] (r : I → ℝ), (∀ i,r i∈Icc 0 s) →
      IndepFun (fun w i => B (r i) w) (fun w => B T w-B s w) P)
    {R μ : ℝ} (rp : 0<R) (mp : 0<μ) (x : ℝ) :
    P.real {w | ∃ t≥R,B t w-B R w+μ*(t-R)≤-x/2}≤exp (-μ*x) := by
  let Y := fun (t : NNReal) w => B (R+t) w-B R w
  have ym t : Measurable (Y t) := (bm _).sub (bm _)
  have pos (t : NNReal) : 0<R+(t:ℝ) := add_pos_of_pos_of_nonneg rp t.2
  have law (t : NNReal) : P.map (Y t)=gaussianReal 0 t := by
    simpa [Y] using gauss _ (pos t) R ⟨rp.le,le_add_of_nonneg_right t.2⟩
  have inc (s t : NNReal) : (fun w => Y t w-Y s w)=(fun w => B (R+t) w-B (R+s) w) :=
    funext fun w => by dsimp [Y];ring
  have norm (s t : NNReal) (st : s≤t) : (R+(t:ℝ)-(R+s)).toNNReal=t-s := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by exact sub_nonneg.mpr (add_le_add_left (show (s:ℝ)≤t from st) R)), NNReal.coe_sub st];ring
  have gi (s t : NNReal) (st : s≤t) : P.map (fun w => Y t w-Y s w)=gaussianReal 0 (t-s) := by
    rw [inc,←norm s t st]
    exact gauss _ (pos t) _ ⟨(pos s).le,add_le_add_left (show (s:ℝ)≤t from st) R⟩
  have fi (s t : NNReal) (st : s≤t) (E : Finset (Iic s)) :
      IndepFun (fun w (i : E) => Y i.val.val w) (fun w => Y t w-Y s w) P := by
    let r : Option E → ℝ := fun o => o.elim R (fun i => R+i.val.val)
    have cap (i : Option E) : r i∈Icc 0 (R+s) := by
      cases i with
      | none => exact ⟨rp.le,le_add_of_nonneg_right s.2⟩
      | some i => exact ⟨(pos _).le,add_le_add_left (show (i.val.val:ℝ)≤s from i.val.property) R⟩
    have h := future _ (pos t) _ ⟨(pos s).le,add_le_add_left (show (s:ℝ)≤t from st) R⟩ _ r cap
    rw [inc]
    exact h.comp (measurable_pi_lambda _ (fun i => (measurable_pi_apply (some i)).sub (measurable_pi_apply none))) measurable_id
  have ct : ∀ᵐ w ∂P,Continuous (fun t => Y t w) := by
    filter_upwards [paths] with w hw
    exact (hw.comp_continuous (continuous_const.add NNReal.continuous_coe) (fun t => (pos t).le)).sub continuous_const
  apply (measureReal_mono (μ:=P) _).trans (brownian_drift_future_hit P Y ym law gi fi ct mp x)
  rintro w ⟨t,ht,h⟩
  refine ⟨(t-R).toNNReal,?_⟩
  simpa [Y,Real.coe_toNNReal _ (sub_nonneg.mpr ht),add_sub_cancel_left] using h
end GTAll.Prescribed
