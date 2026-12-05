import GTAll.PhysicalSingleClockQuadratic
import GTAll.PhysicalHistorySurvivalAtom
namespace GTAll.Clocks
open scoped NNReal
open MeasureTheory Set GTAll.ClockQueue

noncomputable def residualGap {m : ℕ} (r : Fin (m+2)) (w : Fin (m+2) → ℝ) :=
  (winnerOutput r w).2.1

theorem original_residual_gap_law {m : ℕ} (r : Fin (m+2)) :
    MeasurePreserving (residualGap r) (clockProduct (m+2)) (gapLaw m) := by
  have outer : MeasurePreserving Prod.snd ((choiceLaw m).prod ((gapLaw m).prod (clockProduct m)))
      ((gapLaw m).prod (clockProduct m)) := ⟨measurable_snd,by simp⟩
  have inner : MeasurePreserving Prod.fst ((gapLaw m).prod (clockProduct m)) (gapLaw m) :=
    ⟨measurable_fst,by simp⟩
  exact inner.comp (outer.comp (adaptive_step r))

/-- Winner and time of the first reported ring, with a time strictly past the
horizon as the unambiguous sentinel until the ring occurs. -/
noncomputable def reportedFirstRing {m : ℕ} (r : Fin (m+2)) (t : NNReal)
    (w : Fin (m+2) → ℝ) : Fin (m+1) × ℝ :=
  if residualGap r w≤t then ((winnerOutput r w).1,max 0 (residualGap r w)) else (0,(t:ℝ)+1)

theorem reported_first_measurable {m : ℕ} (r : Fin (m+2)) (t : NNReal) :
    Measurable (reportedFirstRing r t) := by
  have mg := (original_residual_gap_law r).measurable
  exact Measurable.ite (measurableSet_le mg measurable_const)
    ((winner_output_measurable r).fst.prodMk (measurable_const.max mg)) measurable_const

noncomputable def firstMarkedRaceFiltration {m : ℕ} (r : Fin (m+2)) :=
  Filtration.natural (reportedFirstRing r) (fun t => (reported_first_measurable r t).stronglyMeasurable)

/-- Transfer the single clock process to the original iid array in the physical
first-ring filtration which reports the winning label as well as its time.
Neither the reserved lifetime nor a future winning endpoint is observed. -/
theorem original_first_marked_martingale {m : ℕ} (r : Fin (m+2)) (J L : ℝ → ℝ)
    (cj : Continuous J)
    (mart : Martingale (fun (t : NNReal) x => censoredValue J L t x) survivingClockFiltration (gapLaw m)) :
    Martingale (fun (t : NNReal) w => censoredValue J L t (residualGap r w))
      (firstMarkedRaceFiltration r) (clockProduct (m+2)) := by
  let P := clockProduct (m+2)
  let Z := fun (t : NNReal) (x : ℝ) => censoredValue J L t x
  let F := firstMarkedRaceFiltration r
  let f := residualGap r
  have law : MeasurePreserving f P (gapLaw m) := original_residual_gap_law r
  have int (t : NNReal) : Integrable (fun w => Z t (f w)) P :=
    (law.integrable_comp (mart.integrable t).aestronglyMeasurable).2 (mart.integrable t)
  have obs (t : NNReal) : StronglyMeasurable[F t] (reportedFirstRing r t) :=
    (Filtration.adapted_natural (fun u => (reported_first_measurable r u).stronglyMeasurable)) t
  have ad : Adapted F (fun t w => Z t (f w)) := by
    intro t
    let g := fun p : Fin (m+1) × ℝ => if p.2≤(t:ℝ) then J p.2 else L t
    have mg : Measurable g := Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (cj.measurable.comp measurable_snd) measurable_const
    have eq : (fun w => Z t (f w))=g ∘ reportedFirstRing r t := by
      funext w
      by_cases early : residualGap r w≤t
      · simp [Z,f,g,reportedFirstRing,censoredValue,early,max_le t.coe_nonneg early]
      · have after : ¬(t:ℝ)+1≤t := by linarith
        simp [Z,f,g,reportedFirstRing,censoredValue,early,after]
    change StronglyMeasurable[F t] (fun w => Z t (f w))
    rw [eq];exact (mg.comp (obs t).measurable).stronglyMeasurable
  refine ⟨ad,?_⟩
  intro s t st
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (int t)
    (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E hp _
  let D := fun w => Z t (f w)-Z s (f w)
  have zeroEarly (w) (h : f w≤(s:ℝ)) : D w=0 := by simp [D,Z,censoredValue,h,h.trans (show (s:ℝ)≤t from st)]
  have constAlive (x y) (hx : (s:ℝ)<f x) (hy : (s:ℝ)<f y) : (x∈E ↔ y∈E) := by
    apply natural_observation_events (reportedFirstRing r) _ s x y _ hp
    intro u hu
    have lx : ¬residualGap r x≤u := not_le_of_gt (lt_of_le_of_lt (show (u:ℝ)≤s from hu) hx)
    have ly : ¬residualGap r y≤u := not_le_of_gt (lt_of_le_of_lt (show (u:ℝ)≤s from hu) hy)
    simp [reportedFirstRing,lx,ly]
  have mean (u : NNReal) : (∫ w,Z u (f w) ∂P)=∫ x,Z u x ∂gapLaw m := by
    rw [←law.map_eq]
    exact (integral_map law.measurable.aemeasurable (law.map_eq.symm ▸ (mart.integrable u).aestronglyMeasurable)).symm
  have total : (∫ w,D w ∂P)=0 := by
    have eq := mart.setIntegral_eq st (s:=univ) MeasurableSet.univ
    simp only [setIntegral_univ] at eq
    dsimp only [D]
    rw [integral_sub (int t) (int s),mean,mean]; exact sub_eq_zero.mpr eq.symm
  suffices h : (∫ w in E,D w ∂P)=0 by
    dsimp only [D] at h
    rw [integral_sub (int t).integrableOn (int s).integrableOn] at h
    linarith
  rw [←integral_indicator (F.le s _ hp)]
  by_cases has : ∃ w,w∈E ∧ (s:ℝ)<f w
  · obtain ⟨x,hx,sx⟩ := has
    have eq : E.indicator D=D := by
      funext w
      by_cases hw : w∈E
      · exact indicator_of_mem hw _
      · have before : f w≤s := le_of_not_gt fun sw => hw ((constAlive x w sx sw).mp hx)
        rw [indicator_of_not_mem hw,zeroEarly w before]
    rw [eq];exact total
  · have eq : E.indicator D=0 := by
      funext w
      by_cases hw : w∈E
      · have before : f w≤s := le_of_not_gt fun sw => has ⟨w,hw,sw⟩
        rw [indicator_of_mem hw,zeroEarly w before];rfl
      · rw [indicator_of_not_mem hw];rfl
    simp [eq]
end GTAll.Clocks
