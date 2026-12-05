import GTAll.PhysicalOriginalExponentialMartingale
namespace GTAll.Clocks
open MeasureTheory Real Set Filter Topology GTAll.ClockQueue GTAll.Pairing

theorem jump_path_right_continuous {E : Type*} (w : E → ℝ) (p : List (E × E)) (g : ℝ → ℝ) (t : NNReal) :
    ContinuousWithinAt (fun (v : NNReal) => (p.map (fun e => if w e.2≤(v:ℝ) then g (w e.2) else 0)).sum) (Ici t) t := by
  induction p with
  | nil => simpa using (continuousWithinAt_const (b:=(0:ℝ)) (s:=Ici t) (x:=t))
  | cons e p ih =>
    simp only [List.map_cons,List.sum_cons]
    apply ContinuousWithinAt.add _ ih
    by_cases hit : w e.2≤(t:ℝ)
    · apply (continuousWithinAt_const (b:=g (w e.2)) (s:=Ici t) (x:=t)).congr_of_eventuallyEq_of_mem _ (le_refl t)
      filter_upwards [self_mem_nhdsWithin] with v hv
      simp [hit.trans (show (t:ℝ)≤v from hv)]
    · apply (continuousWithinAt_const (b:=(0:ℝ)) (s:=Ici t) (x:=t)).congr_of_eventuallyEq_of_mem _ (le_refl t)
      have near : ∀ᶠ v : NNReal in 𝓝 t,(v:ℝ)<w e.2 :=
        NNReal.continuous_coe.continuousAt.tendsto.eventually (gt_mem_nhds (lt_of_not_ge hit))
      filter_upwards [near.filter_mono nhdsWithin_le_nhds] with v hv
      simp [not_le_of_gt hv]

theorem calendar_cost_continuous (F : ℝ → ℝ) (cf : Continuous F) (start b : ℝ) (l : List ℝ) :
    Continuous (fun t : NNReal => calendarCost F t start b l) := by
  induction l generalizing start b with
  | nil => exact continuous_const
  | cons h tail ih =>
    apply Continuous.add _ (ih h (b-2))
    exact continuous_const.mul ((cf.comp (NNReal.continuous_coe.min continuous_const)).sub
      (cf.comp (NNReal.continuous_coe.min continuous_const)))

theorem physical_exponential_path_properties {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    (j : ℝ → ℝ) (cj : Continuous j) :
    let n := k+1
    let P := clockProduct (endCount n)
    let f := markedRingFiltration owner R seed n
    ∃ Z : NNReal → (Fin (endCount n) → ℝ) → ℝ,Martingale Z f P ∧ (∀ t w,0<Z t w) ∧
      ∀ᵐ w ∂P,Z 0 w=1 ∧ ∀ t,Z t w=exp (actualJumpPay owner R seed n j t w-
        actualExposure owner R seed n (fun x => exp (j x)-1) t w) ∧
        ContinuousWithinAt (fun v => Z v w) (Ici t) t := by
  intro n P f
  obtain ⟨Z,mart,pos,eq⟩ := physical_exponential_in_original_filtration k owner R seed j cj
  refine ⟨Z,mart,pos,?_⟩
  let g := fun x => exp (j x)-1
  have cg : Continuous g := (continuous_exp.comp cj).sub continuous_const
  let F := fun u => ∫ x in (0:ℝ)..u,g x
  have df (x) : HasDerivAt F (g x) x := intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable _ _) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  filter_upwards [eq,original_stopped_weighted_exposure owner R seed n (endCount_eq n),
    clocks_positive (endCount n),stopped_exploration owner R seed n (endCount_eq n),clocks_injective (endCount n)]
    with w zeq exposure positive run inj
  obtain ⟨τ,c,d,p,journey,_,same,_⟩ := run
  have stamps := journey_times owner R seed w positive inj journey ClockTrace.start
  have stop : haltTime owner R seed n w=τ := by rw [haltTime,←same,journey_finish journey]
  have samePath : (fun t => Z t w)=(fun t : NNReal => exp
      ((p.map (fun e => if w e.2≤(t:ℝ) then j (w e.2) else 0)).sum-
        calendarCost F t 0 ((endCount n:ℝ)-1) (p.map (fun e => w e.2)))) := by
    funext t
    rw [zeq t]
    unfold actualJumpPay actualExposure
    rw [exposure g cg t t.coe_nonneg,←same,stage_exposure_is_calendar_cost _ _ _ _ _ cg df]
  constructor
  · rw [zeq 0]
    unfold actualJumpPay actualExposure
    have nil : (p.map (fun e => if w e.2≤0 then j (w e.2) else 0)).sum=0 := by
      simp [fun e : Fin (endCount n) × Fin (endCount n) => not_le_of_gt (positive e.2)]
    change exp (( (activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))).map (fun e => if w e.2≤0 then j (w e.2) else 0)).sum - _) = 1
    rw [←same,nil]
    change exp (0-(∫ x in (0:ℝ)..min 0 (haltTime owner R seed n w),_))=1
    rw [stop,min_eq_left stamps.1];simp
  · intro t
    refine ⟨zeq t,?_⟩
    rw [samePath]
    exact continuous_exp.continuousAt.comp_continuousWithinAt
      ((jump_path_right_continuous w p j t).sub (calendar_cost_continuous F cf _ _ _).continuousAt.continuousWithinAt)
end GTAll.Clocks
