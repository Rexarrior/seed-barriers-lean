import GTAll.MaximalEvent

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set Filter

theorem positive_trace_ae (k : ℕ) : ∀ᵐ p ∂traceLaw k,positiveTrace k p := by
  induction k with
  | zero => exact ae_of_all _ fun _ => trivial
  | succ k ih =>
    let m := endCount k
    have hp := gap_positive m
    have p1 := (Measure.quasiMeasurePreserving_fst (μ:=gapLaw m) (ν:=traceLaw k)).tendsto_ae.eventually hp
    have p2 := (Measure.quasiMeasurePreserving_snd (μ:=gapLaw m) (ν:=traceLaw k)).tendsto_ae.eventually ih
    have pair : ∀ᵐ z ∂(gapLaw m).prod (traceLaw k),0<z.1 ∧ positiveTrace k z.2 := p1.and p2
    exact (Measure.quasiMeasurePreserving_snd (μ:=choiceLaw m) (ν:=(gapLaw m).prod (traceLaw k))).tendsto_ae.eventually pair

/-- Signed maximum over the entire real time interval of the complete death
    chain frozen at its final jump. The proof samples the first crossing rule. -/
theorem signed_maximum {r e : ℝ} (r0 : 0<r) (ep : 0<e) (k : ℕ) (k0 : 0<k) (b : Bool) :
    let M := (endCount k:ℝ)
    let B := 2*Real.exp (2*r)
    let v := 4*Real.exp (4*r)*M*r
    (traceLaw k).real {p | ∃ u∈Icc 0 r,e<direction b*observedScore M k 0 u p}≤
      Real.exp (-(e^2)/(2*(v+B*e/3))) := by
  let M := (endCount k:ℝ)
  let B := 2*Real.exp (2*r)
  let v := 4*Real.exp (4*r)*M*r
  have mp : 1<M := by dsimp [M]; rw [endCount_eq]; exact_mod_cast (show 1<2*k by omega)
  have pos : 0<M-1+e := by linarith
  have bp : 0<B := by dsimp [B]; positivity
  have vp : 0<v := by dsimp [v]; have := zero_lt_one.trans mp; positivity
  let θ := e/(v+B*e/3)
  obtain ⟨tp,small,exponent⟩ := optimized_tilt vp bp ep
  let stop := fun j => {t | e≤direction b*queueScore M j t}
  let d := levelDeadline b M e r
  have ms (j) : MeasurableSet (stop j) := by
    apply measurableSet_le measurable_const; dsimp [queueScore]; fun_prop
  have md (j) : Measurable (d j) := by change Measurable (fun t : ℝ => max 0 ((if b then min r (crossingTime M e j) else r)-t)); fun_prop
  have dn (j t) : 0≤d j t := le_max_left _ _
  have cap (j t) (tr : t≤r) : t+d j t≤r := deadline_cap b M e tr j
  have hs : |direction b|=1 := by cases b <;> norm_num [direction]
  have bound := optional_score_chernoff (e:=e) ms md dn cap tp.le hs small k (show (endCount k:ℝ)≤M from le_rfl) r0.le
  have zero : queueScore M k 0=0 := by simp [queueScore,M]
  simp only [zero,sub_zero] at bound
  apply (ENNReal.toReal_mono (measure_ne_top (traceLaw k) _) (measure_mono_ae ?_)).trans (bound.trans_eq ?_)
  · filter_upwards [positive_trace_ae k] with p hp
    rintro ⟨u,hu,h⟩; exact maximal_hit pos b k hu.1 hu.2 p hp h
  · have Bsq : B^2=4*Real.exp (4*r) := by dsimp [B]; rw [show 4*r=2*r+2*r by ring,Real.exp_add]; ring
    have id : budgetRate θ B M*r=θ^2*v/(2*(1-θ*B/3)) := by dsimp [budgetRate,v]; rw [Bsq]; ring
    change Real.exp (-θ*e+budgetRate θ B M*r)=_
    rw [id]; exact congrArg Real.exp exponent

theorem absolute_maximum {r e : ℝ} (r0 : 0<r) (ep : 0<e) (k : ℕ) (k0 : 0<k) :
    let M := (endCount k:ℝ)
    let B := 2*Real.exp (2*r)
    let v := 4*Real.exp (4*r)*M*r
    (traceLaw k).real {p | ∃ u∈Icc 0 r,e< |observedScore M k 0 u p|}≤
      2*Real.exp (-(e^2)/(2*(v+B*e/3))) := by
  let A := fun b => {p : TimeTrace k | ∃ u∈Icc 0 r,e<direction b*observedScore (endCount k) k 0 u p}
  have inc : {p : TimeTrace k | ∃ u∈Icc 0 r,e< |observedScore (endCount k) k 0 u p|} ⊆ A true ∪ A false := by
    rintro p ⟨u,hu,h⟩
    rcases lt_abs.mp h with h|h
    · exact Or.inl ⟨u,hu,by simpa [direction] using h⟩
    · exact Or.inr ⟨u,hu,by simpa [direction] using (show e < -observedScore (endCount k) k 0 u p by linarith)⟩
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add (signed_maximum r0 ep k k0 true) (signed_maximum r0 ep k k0 false)).trans_eq (by ring)))

theorem maximum_zero {e : ℝ} (ep : 0≤e) (k : ℕ) :
    (traceLaw k).real {p | ∃ u∈Icc (0:ℝ) 0,e< |observedScore (endCount k) k 0 u p|}=0 := by
  apply (measureReal_eq_zero_iff).mpr
  apply compl_mem_ae_iff.mp
  change ∀ᵐ p ∂traceLaw k,¬(∃ u∈Icc (0:ℝ) 0,e< |observedScore (endCount k) k 0 u p|)
  filter_upwards [positive_trace_ae k] with p hp
  rintro ⟨u,hu,h⟩
  have eq := le_antisymm hu.2 hu.1
  subst u
  have zero : observedScore (endCount k) k 0 0 p=0 := by
    cases k with
    | zero => simp [observedScore,queueScore,endCount]
    | succ k => simp [observedScore,not_le.mpr hp.1,queueScore]
  rw [zero,abs_zero] at h; exact (not_lt_of_ge ep) h

end GTAll.Clocks
