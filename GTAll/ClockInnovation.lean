import GTAll.ClockRace

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set

/-- Given a designated first end that rings and its observed ringing time,
    every remaining excess lifetime has joint law equal to the original
    independent exponential product. This is a factorisation of joint events
    with arbitrary measurable sets of observed times and full residual vectors. -/
theorem winner_residuals (m : ℕ) (A : Set ℝ) (B : Set (Fin m → ℝ)) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    let P := Measure.pi (fun _ : Fin m => lifetime)
    let win := {w : ℝ × (Fin m → ℝ) | w.1∈A ∧ ∀ i,w.1<w.2 i}
    let after := fun (w : ℝ × (Fin m → ℝ)) i => w.2 i-w.1
    (lifetime.prod P) (win ∩ after ⁻¹' B)=(lifetime.prod P) win * P B := by
  let P := Measure.pi (fun _ : Fin m => lifetime)
  let alive := fun t : ℝ => Set.univ.pi (fun _ : Fin m => Ioi t)
  let W := {w : ℝ × (Fin m → ℝ) | w.1∈A ∧ ∀ i,w.1<w.2 i}
  let F := fun (w : ℝ × (Fin m → ℝ)) i => w.2 i-w.1
  have mw : MeasurableSet W := by
    have eq : W=Prod.fst ⁻¹' A ∩ ⋂ i : Fin m,{w : ℝ × (Fin m → ℝ) | w.1<w.2 i} := by ext; simp [W]
    rw [eq]
    exact (ha.preimage measurable_fst).inter (MeasurableSet.iInter (fun i : Fin m =>
      measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)))
  have mf : Measurable F := measurable_pi_lambda _ (fun i => ((measurable_pi_apply i).comp measurable_snd).sub measurable_fst)
  have positive : ∀ᵐ t ∂lifetime,0≤t := by
    rw [ae_iff]
    apply measure_mono_null (fun x hx => le_of_not_ge hx)
    change lifetime (Iic 0)=0
    exact (measureReal_eq_zero_iff).mp (by rw [←cdf_eq_real]; simpa [lifetime,exponentialCDFReal] using exponentialCDFReal_eq (r:=1) zero_lt_one 0)
  have row (t : ℝ) (ht : 0≤t) : P (Prod.mk t ⁻¹' (W ∩ F ⁻¹' B))=P (Prod.mk t ⁻¹' W)*P B := by
    by_cases inside : t∈A
    · let S := fun (w : Fin m → ℝ) i => w i-t
      have sm : Measurable S := measurable_pi_lambda _ (fun i => (measurable_pi_apply i).sub measurable_const)
      have win : Prod.mk t ⁻¹' W=alive t := by ext; simp [W,inside,alive,Set.mem_pi]
      have pre : Prod.mk t ⁻¹' (W ∩ F ⁻¹' B)=S ⁻¹' B ∩ alive t := by
        rw [preimage_inter,win,inter_comm]; rfl
      have law := congrArg (fun q : Measure (Fin m → ℝ) => q B) (residual_array m ht)
      change (P.restrict (alive t)).map S B=(ENNReal.ofReal (Real.exp (-t))^m • P) B at law
      rw [Measure.map_apply sm hb,Measure.restrict_apply (sm hb),Measure.smul_apply,smul_eq_mul] at law
      rw [pre,law,win]; congr 1
      rw [show P (alive t)=∏ _i : Fin m,lifetime (Ioi t) from Measure.pi_pi _ _,clock_tail ht]
      simp
    · have win : Prod.mk t ⁻¹' W=∅ := by ext; simp [W,inside]
      rw [preimage_inter,win,empty_inter,measure_empty,zero_mul]
  change (lifetime.prod P) (W ∩ F ⁻¹' B)=(lifetime.prod P) W*P B
  rw [Measure.prod_apply (mw.inter (mf hb)),Measure.prod_apply mw]
  calc _ = ∫⁻ t,P (Prod.mk t ⁻¹' W)*P B ∂lifetime := lintegral_congr_ae (positive.mono row)
       _ = _ := lintegral_mul_const _ (measurable_measure_prodMk_left mw)

end GTAll.Clocks
