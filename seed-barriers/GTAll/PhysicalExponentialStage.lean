import GTAll.PhysicalCalendarTestTransfer
import GTAll.PhysicalRankCrossProducts
namespace GTAll.Clocks
open MeasureTheory Real

theorem exponential_single_stage (m : ℕ) (start : ℝ) {j F : ℝ → ℝ}
    (cj : Continuous j) (df : ∀ x,HasDerivAt F (exp (j x)-1) x) :
    let r := (m:ℝ)+1
    Martingale (fun (t : NNReal) w => exp (censoredValue
      (afterStage 0 r start j F) (beforeStage 0 r start F) t w)) survivingClockFiltration (gapLaw m) := by
  intro r
  let L := beforeStage 0 r start F
  let H := afterStage 0 r start j F
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  have ch : Continuous (fun u => exp (H u)) := by dsimp [H,afterStage,beforeStage];fun_prop
  have mart : Martingale (fun (t : NNReal) w => censoredValue (fun u => exp (H u)) (fun u => exp (L u)) t w)
      survivingClockFiltration (gapLaw m) := by
    apply censored_balance_martingale _ _ _ ch
    intro s t st
    have rp : 0<r := by dsimp [r];positivity
    apply censored_gap_drift_balance rp s.coe_nonneg (show (s:ℝ)≤t from st)
      (fun u => exp (H u)) (fun u => exp (L u)) ch
    intro u
    have derivative := ((hasDerivAt_const u (0:ℝ)).sub
      (((((df (start+u)).comp u ((hasDerivAt_id u).const_add start)).sub_const (F start)).const_mul r))).exp
    convert derivative using 1
    dsimp [H,L,afterStage,beforeStage]
    rw [exp_add];ring
  convert mart using 1
  funext t w;unfold censoredValue;split <;> rfl

theorem frozen_predecessor_sum {k : ℕ} (i : Fin (k+1)) (t T : NNReal) (leT : t≤T)
    (w : Fin (k+1) → ℝ) (started : rankEntry w i≤t) (j F : ℝ → ℝ) :
    (∑ b ∈ Finset.Iio i,weightedAtRank j F b T ((isolatedGap i).symm ((isolatedGap i w).1,0)))=
      ∑ b ∈ Finset.Iio i,weightedAtRank j F b t w :=
  Finset.sum_congr rfl (fun _ hb => predecessor_weight_stable (Finset.mem_Iio.mp hb) t T leT w started j F)

noncomputable def relativeExponential {n : ℕ} (j F : ℝ → ℝ) (i : Fin n) (t : NNReal) (w : Fin n → ℝ) :=
  exp (∑ b ∈ Finset.Iio i,weightedAtRank j F b t w)*(exp (weightedAtRank j F i t w)-1)

theorem exponential_increment_is_martingale {k h : ℕ} (i : Fin (k+1)) (live : i.val<h)
    {j F : ℝ → ℝ} (cj : Continuous j) (df : ∀ x,HasDerivAt F (exp (j x)-1) x) :
    Martingale (relativeExponential j F i) (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  have pa (t : NNReal) : Measurable[rankCalendarFiltration (k+1) h t]
      (fun w => ∑ b ∈ Finset.Iio i,weightedAtRank j F b t w) :=
    Finset.measurable_sum _ (fun b hb => (weighted_at_rank_adapted b (Nat.lt_trans (show b < i from Finset.mem_Iio.mp hb) live) cj cf t).measurable)
  have ad : Adapted (rankCalendarFiltration (k+1) h) (relativeExponential j F i) := by
    intro t
    exact ((Real.measurable_exp.comp (pa t)).mul ((Real.measurable_exp.comp
      (weighted_at_rank_adapted i live cj cf t).measurable).sub measurable_const)).stronglyMeasurable
  apply calendar_martingale_from_censored_sections i _ ad
  · intro t
    choose C cb using fun b : Fin (k+1) => weighted_rank_uniform_bound b t cj cf
    let D := ∑ b ∈ Finset.Iio i,C b
    have bound (w) : (∑ b ∈ Finset.Iio i,weightedAtRank j F b t w)≤D :=
      Finset.sum_le_sum (fun b _ => (le_abs_self _).trans (cb b w))
    apply (integrable_const (exp D*(exp (C i)+1))).mono' ((ad t).mono ((rankCalendarFiltration (k+1) h).le t)).aestronglyMeasurable
    filter_upwards with w
    change |relativeExponential j F i t w|≤_
    rw [relativeExponential,abs_mul,abs_of_pos (exp_pos _)]
    apply mul_le_mul (exp_le_exp.mpr (bound w)) _ (abs_nonneg _) (exp_pos _).le
    apply (abs_sub _ _).trans
    rw [abs_of_pos (exp_pos _),abs_one]
    exact add_le_add_right (exp_le_exp.mpr ((le_abs_self _).trans (cb i w))) _
  · intro T
    let e := isolatedGap i
    let start := fun y => rankEntry (e.symm (y,0)) i
    let mult := fun y => exp (∑ b ∈ Finset.Iio i,weightedAtRank j F b T (e.symm (y,0)))
    let r := (otherPartners i:ℝ)+1
    let Z := fun y (u : NNReal) w => mult y*(exp (censoredValue (afterStage 0 r (start y) j F)
      (beforeStage 0 r (start y) F) u w)-1)
    refine ⟨Z,?_,?_⟩
    · intro y
      exact ((exponential_single_stage (otherPartners i) (start y) cj df).sub
        (martingale_const _ _ (1:ℝ))).smul (mult y)
    · intro u hu
      have pos := (coordinate_law (fun b : Fin (k+1) => gapLaw (otherPartners b)) i).quasiMeasurePreserving.ae (gap_positive _)
      filter_upwards [pos] with w pw
      dsimp only [Z,relativeExponential]
      have eq := isolated_weight_matches i u w 0 j F pw
      dsimp only at eq
      rw [show censoredValue _ _ _ _=weightedAtRank j F i u w from eq.trans (zero_add _)]
      by_cases started : rankEntry w i≤u
      · have same := frozen_predecessor_sum i u T hu w started j F
        exact congrArg (fun a => exp a*(exp (weightedAtRank j F i u w)-1)) same
      · simp [rank_weight_zero_before_entry i u w (lt_of_not_ge started) j F]
end GTAll.Clocks
