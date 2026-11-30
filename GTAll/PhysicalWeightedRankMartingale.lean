import GTAll.PhysicalWeightedRankProcess
import GTAll.PhysicalRankCountingMartingale
namespace GTAll.Clocks
open MeasureTheory Set Finset

noncomputable def beforeStage (a rate start : ℝ) (F : ℝ → ℝ) (u : ℝ) :=
  a-rate*(F (start+u)-F start)
noncomputable def afterStage (a rate start : ℝ) (g F : ℝ → ℝ) (u : ℝ) :=
  beforeStage a rate start F u+g (start+u)

theorem stage_antiderivative_martingale (m : ℕ) (a start : ℝ) {g F : ℝ → ℝ}
    (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) :
    let r := (m:ℝ)+1
    Martingale (fun (t : NNReal) x => censoredValue (afterStage a r start g F) (beforeStage a r start F) t x)
      survivingClockFiltration (gapLaw m) := by
  intro r
  have rp : 0<r := by dsimp [r];positivity
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  have cl : Continuous (beforeStage a r start F) := by unfold beforeStage;fun_prop
  have ch : Continuous (afterStage a r start g F) := by unfold afterStage;fun_prop
  apply censored_balance_martingale _ _ _ ch
  intro s t st
  apply censored_gap_drift_balance rp s.coe_nonneg (show (s:ℝ)≤t from st) _ _ ch
  intro u
  have deriv := (df (start+u)).comp u ((hasDerivAt_id u).const_add start)
  have d := (hasDerivAt_const u a).sub (((deriv.sub_const (F start)).const_mul r))
  convert d using 1
  dsimp [beforeStage,afterStage];ring

theorem isolated_weight_matches {k : ℕ} (i : Fin (k+1)) (t : NNReal) (w : Fin (k+1) → ℝ)
    (a : ℝ) (g F : ℝ → ℝ) (positive : 0<w i) :
    let p := isolatedGap i w
    let start := rankEntry ((isolatedGap i).symm (p.1,0)) i
    let rate := (otherPartners i:ℝ)+1
    censoredValue (afterStage a rate start g F) (beforeStage a rate start F) (gapAge i t p.1) p.2=
      a+weightedAtRank g F i t w := by
  intro p start rate
  have actual : start=rankEntry w i := by
    have h := rank_entry_frozen i p.1 0 p.2 i le_rfl
    simpa only [Prod.mk.eta,p,MeasurableEquiv.symm_apply_apply] using h
  have age : (gapAge i t p.1:ℝ)=max ((t:ℝ)-start) 0 := rfl
  have val : p.2=w i := rfl
  rw [val,age]
  unfold weightedAtRank clippedEntry clippedFinish countAtRank rankFinish
  rw [←actual,max_eq_right positive.le]
  by_cases begun : start≤t
  · rw [max_eq_left (sub_nonneg.mpr begun),min_eq_right begun]
    by_cases done : start+w i≤t
    · have hit : w i≤(t:ℝ)-start := by linarith
      simp [censoredValue,afterStage,beforeStage,done,hit,max_eq_right positive.le,min_eq_right done,rate];ring
    · have late : ¬w i≤(t:ℝ)-start := by linarith
      simp [censoredValue,beforeStage,done,late,min_eq_left (le_of_not_ge done),rate];ring
  · have late : ¬start+w i≤t := by linarith
    simp [max_eq_right (by linarith : (t:ℝ)-start≤0),censoredValue,beforeStage,not_le_of_gt positive,
      min_eq_left (le_of_not_ge late),min_eq_left (le_of_not_ge begun),late]

theorem weighted_at_each_physical_rank {k h : ℕ} (i : Fin (k+1)) (live : i.val<h) {g F : ℝ → ℝ}
    (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) :
    Martingale (weightedAtRank g F i) (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  let Q := waitingVectorLaw (k+1)
  let e := isolatedGap i
  let start := fun y => rankEntry (e.symm (y,0)) i
  let r := (otherPartners i:ℝ)+1
  let Z := fun y (t : NNReal) x => censoredValue (afterStage 0 r (start y) g F) (beforeStage 0 r (start y) F) t x
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  have pos : ∀ᵐ w ∂Q,0<w i := (coordinate_law (fun j : Fin (k+1) => gapLaw (otherPartners j)) i).quasiMeasurePreserving.ae (gap_positive _)
  have agree (t : NNReal) : (fun w => Z (e w).1 (gapAge i t (e w).1) (e w).2)=ᵐ[Q] weightedAtRank g F i t :=
    pos.mono fun w pw => by simpa only [zero_add] using isolated_weight_matches i t w 0 g F pw
  have int (t : NNReal) := weighted_at_rank_integrable i live t cg cf Q
  have ad := weighted_at_rank_adapted i live cg cf
  refine ⟨ad,?_⟩
  intro s t st
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((rankCalendarFiltration (k+1) h).le s)
    (int t) (fun _ _ _ => (int s).integrableOn) _ (ad s).aestronglyMeasurable
  intro E past _
  have incr := independent_coordinate_past_test i (gapAge i s) (gapAge i t)
    (fun y => Real.toNNReal_mono (sub_le_sub_right (show (s:ℝ)≤t from st) _))
    Z (fun y => stage_antiderivative_martingale (otherPartners i) 0 (start y) cg df) E
    ((rankCalendarFiltration (k+1) h).le s _ past) (rank_calendar_past_surviving h i s past) (by
      intro u hu
      rcases hu with eq|eq
      · subst u;exact (int s).congr (agree s).symm
      · have id : u=gapAge i t := Set.mem_singleton_iff.mp eq
        subst u;exact (int t).congr (agree t).symm)
  have replace (u : NNReal) :
      (∫ w in E,Z (e w).1 (gapAge i u (e w).1) (e w).2 ∂Q)=∫ w in E,weightedAtRank g F i u w ∂Q :=
    integral_congr_ae (ae_restrict_of_ae (agree u))
  exact (replace s).symm.trans (incr.trans (replace t))
end GTAll.Clocks
