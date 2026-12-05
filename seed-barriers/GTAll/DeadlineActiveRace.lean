import GTAll.RaceTransition

namespace GTAll.Clocks
open Finset MeasureTheory ProbabilityTheory Set
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

def activeShift (A : Finset I) (t : ℝ) (x : I → ℝ) (i : I) := if i∈A then x i-t else x i

def activeSurvival (A : Finset I) (t : ℝ) : Set (I → ℝ) :=
  Set.univ.pi (fun i => if i∈A then Ioi t else Set.univ)

/-- Age only clocks already active; clocks awaiting future births are
still untouched independent durations on their original coordinates. -/
theorem active_residual_law (A : Finset I) {t : ℝ} (ht : 0≤t) :
    let P := Measure.pi (fun _ : I => lifetime)
    (P.restrict (activeSurvival A t)).map (activeShift A t)=
      ENNReal.ofReal (Real.exp (-t))^A.card • P := by
  let c := ENNReal.ofReal (Real.exp (-t))
  let coeff (i : I) := if i∈A then c else 1
  let pre (i : I) := lifetime.restrict (if i∈A then Ioi t else Set.univ)
  let post (i : I) := coeff i • lifetime
  let g (i : I) (y : ℝ) := if i∈A then y-t else y
  have mp (i : I) : MeasurePreserving (g i) (pre i) (post i) := by
    by_cases mem : i∈A
    · simpa [g,pre,post,coeff,mem,c] using
        (show MeasurePreserving (fun y : ℝ => y-t) (lifetime.restrict (Ioi t)) (c • lifetime) from
          ⟨measurable_id.sub measurable_const,residual_measure ht⟩)
    · simpa [g,pre,post,coeff,mem] using (MeasurePreserving.id lifetime)
  haveI (i : I) : IsFiniteMeasure (pre i) := by dsimp [pre]; infer_instance
  haveI (i : I) : IsFiniteMeasure (post i) := by
    by_cases mem : i∈A
    · simp only [post,coeff,mem,if_true]; exact ⟨by simp [c,Measure.smul_apply]⟩
    · simp only [post,coeff,mem,if_false,one_smul]; infer_instance
  dsimp only
  unfold activeSurvival
  rw [Measure.restrict_pi_pi]
  change (Measure.pi pre).map (fun x i => g i (x i))=c^A.card • _
  rw [(measurePreserving_pi pre post mp).map_eq]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [post,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  simp [coeff,←Finset.prod_filter]

/-- The joint transition kernel on a fixed winner with an arbitrary set
of active rivals. All other not-yet-born labels stay in the residual
vector, including their full dependence on the future event B. -/
theorem active_race_event (A : Finset I) (D : Set ℝ) (B : Set (I → ℝ))
    (mD : MeasurableSet D) (mB : MeasurableSet B) :
    let P := Measure.pi (fun _ : I => lifetime)
    (lifetime.prod P) {w | w.1∈D ∧ (∀ i∈A,w.1<w.2 i) ∧ activeShift A w.1 w.2∈B}=
      ENNReal.ofReal (((A.card:ℝ)+1)⁻¹)*expMeasure ((A.card:ℝ)+1) D*P B := by
  let P := Measure.pi (fun _ : I => lifetime)
  let E := {w : ℝ × (I → ℝ) | w.1∈D ∧ (∀ i∈A,w.1<w.2 i) ∧ activeShift A w.1 w.2∈B}
  have shift : Measurable (fun w : ℝ × (I → ℝ) => activeShift A w.1 w.2) := by
    apply measurable_pi_lambda; intro i
    by_cases mem : i∈A <;> simp only [activeShift,mem,if_true,if_false] <;> fun_prop
  have mE : MeasurableSet E := by
    have eq : E=Prod.fst ⁻¹' D ∩ ((⋂ i∈A,{w : ℝ × (I → ℝ) | w.1<w.2 i}) ∩
      (fun w : ℝ × (I → ℝ) => activeShift A w.1 w.2) ⁻¹' B) := by ext w; simp [E]
    rw [eq]; exact (mD.preimage measurable_fst).inter ((MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)).inter (shift mB))
  have row (t) (ht : 0≤t) :
      P (Prod.mk t ⁻¹' E)=D.indicator (fun s => ENNReal.ofReal (Real.exp (-(A.card:ℝ)*s))) t*P B := by
    by_cases hd : t∈D
    · have eq : Prod.mk t ⁻¹' E=(activeShift A t ⁻¹' B)∩activeSurvival A t := by
        ext y
        simp only [E,Set.mem_preimage,Set.mem_setOf_eq,hd,true_and,Set.mem_inter_iff,activeSurvival,Set.mem_pi,Set.mem_univ]
        constructor
        · rintro ⟨surv,keep⟩; refine ⟨keep,fun i _ => ?_⟩
          by_cases mem : i∈A <;> simp [mem,surv]
        · rintro ⟨keep,surv⟩; exact ⟨fun i mem => by simpa [mem] using surv i trivial,keep⟩
      have law := congrArg (fun q : Measure (I → ℝ) => q B) (active_residual_law A ht)
      have m : Measurable (activeShift A t) := shift.comp (measurable_const.prodMk measurable_id)
      change (P.restrict (activeSurvival A t)).map (activeShift A t) B=(ENNReal.ofReal (Real.exp (-t))^A.card • P) B at law
      rw [Measure.map_apply m mB,Measure.restrict_apply (m mB),Measure.smul_apply,smul_eq_mul] at law
      rw [eq,law,Set.indicator_of_mem hd]
      congr 1
      rw [←ENNReal.ofReal_pow (by positivity),←Real.exp_nat_mul]; congr 2; ring
    · have eq : Prod.mk t ⁻¹' E=∅ := by ext; simp [E,hd]
      simp [eq,hd]
  have non : ∀ᵐ t ∂lifetime,0≤t := by
    rw [ae_iff]; apply measure_mono_null (fun t h => le_of_not_ge h)
    change lifetime (Iic 0)=0
    exact (measureReal_eq_zero_iff).mp (by rw [←cdf_eq_real]; simpa [lifetime,exponentialCDFReal] using exponentialCDFReal_eq (r:=1) zero_lt_one 0)
  change (lifetime.prod P) E=_
  rw [Measure.prod_apply mE]
  calc
    _ = ∫⁻ t,D.indicator (fun s => ENNReal.ofReal (Real.exp (-(A.card:ℝ)*s))) t*P B ∂lifetime := lintegral_congr_ae (non.mono row)
    _ = _ := by rw [lintegral_mul_const _ ((by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(A.card:ℝ)*s)))).indicator mD),
          lintegral_indicator mD,tilted_lifetime A.card D mD]

end GTAll.Clocks
