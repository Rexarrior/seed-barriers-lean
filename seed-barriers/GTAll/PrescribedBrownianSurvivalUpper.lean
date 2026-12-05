import GTAll.AnnealedCDFContinuity
namespace GTAll.Prescribed
open Set MeasureTheory ProbabilityTheory

/-- The infinite-horizon persistence probability in the statement, including
the paper's convention at zero and negative starting heights. -/
noncomputable def parabolicSurvival {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ → Ω → ℝ) (x ℓ : ℝ) : ℝ :=
  if 0<x then P.real {ω | 0<sInf ((fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Ici 0)} else 0

/-- A single original Gaussian observation at time one yields a strict
upper bound on the infinite-horizon parabolic persistence probability. -/
theorem parabolic_survival_lt_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (meas : Measurable (B 1)) (normal : P.map (B 1)=gaussianReal 0 1)
    (x ℓ : ℝ) : parabolicSurvival P B x ℓ<1 := by
  by_cases xp : 0<x
  · let a := ℓ-x-1/2
    let bad := B 1 ⁻¹' Iio a
    have badMeas : MeasurableSet bad := meas measurableSet_Iio
    have nz : gaussianReal 0 1 (Iio a)≠0 := by
      intro h
      have zero := gaussianReal_absolutelyContinuous' (0:ℝ) one_ne_zero h
      rw [Real.volume_Iio] at zero
      exact ENNReal.top_ne_zero zero
    have pos : 0<P.real bad := lt_of_le_of_ne measureReal_nonneg (Ne.symm (fun z => nz (by
      rw [←normal,Measure.map_apply meas measurableSet_Iio]
      exact (measureReal_eq_zero_iff (measure_ne_top P bad)).mp z)))
    have incl : {ω | 0<sInf ((fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Ici 0)} ⊆ badᶜ := by
      intro ω above below
      let vals := (fun t : ℝ => x+B t ω-ℓ*t+t^2/2) '' Ici 0
      change 0<sInf vals at above
      have bounded : BddBelow vals := by
        by_cases h : BddBelow vals
        · exact h
        · exact False.elim ((ne_of_gt above) (Real.sInf_of_not_bddBelow h))
      have one : x+B 1 ω-ℓ*1+(1:ℝ)^2/2∈vals := ⟨(1:ℝ),show (0:ℝ)≤1 by norm_num,rfl⟩
      have upper := csInf_le bounded one
      change B 1 ω<ℓ-x-1/2 at below
      linarith only [above,below,upper]
    rw [parabolicSurvival,if_pos xp]
    apply (measureReal_mono (μ:=P) incl).trans_lt
    rw [measureReal_compl badMeas,measureReal_univ_eq_one]
    linarith only [pos]
  · simp [parabolicSurvival,xp]
end GTAll.Prescribed
