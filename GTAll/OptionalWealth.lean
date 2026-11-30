import GTAll.GapWealth
import GTAll.ObservedTranscript

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

instance (k : ℕ) : IsProbabilityMeasure (traceLaw k) := by
  induction k with
  | zero => change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  | succ k ih =>
    change IsProbabilityMeasure ((choiceLaw (endCount k)).prod ((gapLaw (endCount k)).prod (traceLaw k)))
    infer_instance

/-- If the current state is stopped, wealth is frozen. Otherwise, wait to the
    prescribed finite nonnegative deadline or one ring. A future stake uses only
    the number of remaining pairs and the already observed absolute time. -/
noncomputable def stoppedWealth (f : ℝ → ℝ) (stop : ℕ → Set ℝ) (deadline : ℕ → ℝ → ℝ) :
    (k : ℕ) → ℝ → TimeTrace k → ℝ≥0∞
  | 0,_,_ => 1
  | k+1,t,path => by
    classical
    let m := endCount k
    let rate := (m:ℝ)+1
    let s := path.2.1
    let h := deadline k t
    exact if t∈stop (k+1) then 1 else if s∈Ioc 0 h then
      ENNReal.ofReal (ringFactor f rate t s)*stoppedWealth f stop deadline k (t+s) path.2.2
      else ENNReal.ofReal (quietFactor f rate t h)

theorem wealth_measurable {f : ℝ → ℝ} (hf : Continuous f) {stop : ℕ → Set ℝ} (ms : ∀ k,MeasurableSet (stop k))
    {deadline : ℕ → ℝ → ℝ} (md : ∀ k,Measurable (deadline k)) (k : ℕ) :
    Measurable (fun z : ℝ × TimeTrace k => stoppedWealth f stop deadline k z.1 z.2) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let m := endCount k
    let X := ℝ × (Fin (m+1) × (ℝ × TimeTrace k))
    let t := fun z : X => z.1
    let s := fun z : X => z.2.2.1
    let p := fun z : X => z.2.2.2
    have mt : Measurable t := measurable_fst
    have mg : Measurable s := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have mp : Measurable p := measurable_snd.comp (measurable_snd.comp measurable_snd)
    have mh := (md k).comp mt
    have event : MeasurableSet {z : X | s z∈Ioc 0 (deadline k (t z))} :=
      (measurableSet_lt measurable_const mg).inter (measurableSet_le mg mh)
    have cont := gap_factors_continuous hf ((m:ℝ)+1)
    have rec := ih.comp ((mt.add mg).prodMk mp)
    have ring := (cont.2.measurable.comp (mt.prodMk mg)).ennreal_ofReal.mul rec
    have quiet := (cont.1.measurable.comp (mt.prodMk mh)).ennreal_ofReal
    exact measurable_const.ite ((ms (k+1)).preimage mt) (ring.ite event quiet)

theorem stopped_wealth_mean {f : ℝ → ℝ} (hf : Continuous f) {stop : ℕ → Set ℝ} (ms : ∀ k,MeasurableSet (stop k))
    {deadline : ℕ → ℝ → ℝ} (md : ∀ k,Measurable (deadline k)) (nonneg : ∀ k t,0≤deadline k t) (k : ℕ) (t : ℝ) :
    (∫⁻ path,stoppedWealth f stop deadline k t path ∂traceLaw k)=1 := by
  classical
  induction k generalizing t with
  | zero => simp [stoppedWealth,traceLaw]
  | succ k ih =>
    let m := endCount k
    let h := deadline k t
    let rate := (m:ℝ)+1
    by_cases done : t∈stop (k+1)
    · simp [stoppedWealth,done]
    let pay := fun (s : ℝ) (p : TimeTrace k) => if s∈Ioc 0 h then
        ENNReal.ofReal (ringFactor f rate t s)*stoppedWealth f stop deadline k (t+s) p
          else ENNReal.ofReal (quietFactor f rate t h)
    have mf : Measurable (Function.uncurry pay) := by
      have rec := wealth_measurable hf ms md k
      have cont := gap_factors_continuous hf rate
      exact ((cont.2.measurable.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal.mul
        (rec.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))).ite
        (measurableSet_Ioc.preimage measurable_fst) measurable_const
    have inner (s : ℝ) : (∫⁻ p,pay s p ∂traceLaw k)=if s∈Ioc 0 h then ENNReal.ofReal (ringFactor f rate t s) else ENNReal.ofReal (quietFactor f rate t h) := by
      by_cases hit : s∈Ioc 0 h
      · simp only [pay,hit,if_true]
        have meas : Measurable (stoppedWealth f stop deadline k (t+s)) :=
          (wealth_measurable hf ms md k).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ meas,ih, mul_one]
      · simp only [pay,hit,if_false]; simp
    have omitChoice : (∫⁻ path,stoppedWealth f stop deadline (k+1) t path ∂traceLaw (k+1))=
        ∫⁻ v,Function.uncurry pay v ∂(gapLaw m).prod (traceLaw k) := by
      change (∫⁻ path,stoppedWealth f stop deadline (k+1) t path ∂(choiceLaw m).prod ((gapLaw m).prod (traceLaw k)))=_
      simp only [stoppedWealth,done,if_false]
      change (∫⁻ path : Fin (m+1) × (ℝ × TimeTrace k),Function.uncurry pay path.2 ∂(choiceLaw m).prod ((gapLaw m).prod (traceLaw k)))=_
      have meas : Measurable (fun path : Fin (m+1) × (ℝ × TimeTrace k) => Function.uncurry pay path.2) := mf.comp measurable_snd
      rw [lintegral_prod _ meas.aemeasurable]; simp
    rw [omitChoice,lintegral_prod _ mf.aemeasurable]
    change (∫⁻ s,(∫⁻ p,pay s p ∂traceLaw k) ∂gapLaw m)=_
    simp_rw [inner]
    rw [show (fun s => if s∈Ioc 0 h then ENNReal.ofReal (ringFactor f rate t s) else ENNReal.ofReal (quietFactor f rate t h))=
        (Ioc 0 h).piecewise (fun s => ENNReal.ofReal (ringFactor f rate t s)) (fun _ => ENNReal.ofReal (quietFactor f rate t h)) from rfl,
      lintegral_piecewise measurableSet_Ioc _ _,setLIntegral_const]
    simpa [mul_comm] using gap_bet_mean m hf t (nonneg k t)

end GTAll.Clocks
