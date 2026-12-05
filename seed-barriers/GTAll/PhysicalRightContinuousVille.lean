import GTAll.PhysicalContinuousVille
namespace GTAll.Clocks
open MeasureTheory Set Filter Topology

theorem physical_ville_over_calendar {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal m) (X : NNReal → Ω → ℝ) (mart : Martingale X F P)
    (nonneg : ∀ t w,0≤X t w) (r : NNReal) {a : ℝ} (positive : 0<a)
    (rc : ∀ᵐ w ∂P,∀ t : NNReal,ContinuousWithinAt (fun v => X v w) (Ici t) t) :
    P.real {w | ∃ t≤r,a<X t w}≤(∫ w,X r w ∂P)/a := by
  obtain ⟨enum,onto⟩ := exists_surjective_nat ℚ
  let grid := fun i => min r ((enum i:ℝ).toNNReal)
  let E := {w | ∃ i,a≤X (grid i) w}
  have inclusion : {w | ∃ t≤r,a<X t w}≤ᵐ[P] E := by
    filter_upwards [rc] with w right h
    obtain ⟨t,cap,lt⟩ := h
    obtain ⟨q,_,above,toT⟩ := Real.exists_seq_rat_strictAnti_tendsto (t:ℝ)
    have lim : Tendsto (fun i => min r ((q i:ℝ).toNNReal)) atTop (𝓝 t) := by
      simpa only [Real.toNNReal_coe,min_eq_right cap] using
        (tendsto_const_nhds (x:=r)).min (continuous_real_toNNReal.continuousAt.tendsto.comp toT)
    have keep : ∀ i,t≤min r ((q i:ℝ).toNNReal) := fun i => le_min cap
      (by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono ((above i).le))
    have full := (right t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall keep⟩)
    obtain ⟨i,hi⟩ := (full.eventually (lt_mem_nhds lt)).exists
    obtain ⟨k,eq⟩ := onto (q i)
    exact ⟨k,by simpa [grid,eq] using hi.le⟩
  have price := countable_physical_ville P F X mart nonneg r grid (fun _ => min_le_left _ _) a
  have meas : P.real {w | ∃ t≤r,a<X t w}≤P.real E := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae inclusion)
  exact meas.trans ((le_div_iff₀ positive).mpr (by simpa [E,mul_comm] using price))
end GTAll.Clocks
