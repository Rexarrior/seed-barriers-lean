import GTAll.PhysicalCalendarTestTransfer
namespace GTAll.Clocks
open MeasureTheory Set

theorem predecessor_weight_stable {k : ℕ} {b i : Fin (k+1)} (prior : b < i) (u T : NNReal)
    (endBound : u≤T) (w : Fin (k+1) → ℝ) (begun : rankEntry w i≤u) (g F : ℝ → ℝ) :
    weightedAtRank g F b T ((isolatedGap i).symm ((isolatedGap i w).1,0))=weightedAtRank g F b u w := by
  let e := isolatedGap i
  let p := e w
  let v := e.symm (p.1,0)
  have r : e.symm (p.1,p.2)=w := e.symm_apply_apply w
  have eq : rankEntry v b=rankEntry w b := by
    rw [←r];exact rank_entry_frozen i _ _ _ b prior.le
  have coord : v b=w b := by
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq_iff.mpr prior.ne
    rw [←r,←hj]
    change i.insertNth (α:=fun _ => ℝ) 0 p.1 (i.succAbove j)=i.insertNth (α:=fun _ => ℝ) p.2 p.1 (i.succAbove j)
    simp
  have fin : rankFinish v b=rankFinish w b := by simp only [rankFinish,eq,coord]
  have done := (rank_finish_le_entry w prior).trans begun
  have started : rankEntry w b≤u := (le_add_of_nonneg_right (le_max_left _ _)).trans done
  change weightedAtRank g F b T v=_
  simp [weightedAtRank,clippedEntry,clippedFinish,countAtRank,eq,fin,done,done.trans (show (u:ℝ)≤T from endBound),
    min_eq_right done,min_eq_right started,min_eq_right (done.trans (show (u:ℝ)≤T from endBound)),
    min_eq_right (started.trans (show (u:ℝ)≤T from endBound))]

theorem rank_weight_zero_before_entry {k : ℕ} (i : Fin k) (u : NNReal) (w : Fin k → ℝ)
    (early : (u:ℝ)<rankEntry w i) (g F : ℝ → ℝ) : weightedAtRank g F i u w=0 := by
  have later : (u:ℝ)<rankFinish w i := early.trans_le (le_add_of_nonneg_right (le_max_left _ _))
  simp [weightedAtRank,clippedEntry,clippedFinish,countAtRank,not_le_of_gt later,min_eq_left early.le,min_eq_left later.le]

theorem distinct_physical_rank_product_martingale {k h : ℕ} {b i : Fin (k+1)}
    (prior : b < i) (live : i.val<h) {g F : ℝ → ℝ} (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) :
    Martingale (fun t w => weightedAtRank g F b t w*weightedAtRank g F i t w)
      (rankCalendarFiltration (k+1) h) (waitingVectorLaw (k+1)) := by
  have lb : b.val<h := Nat.lt_trans prior live
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  have ad := fun u => (weighted_at_rank_adapted b lb cg cf u).mul (weighted_at_rank_adapted i live cg cf u)
  apply calendar_martingale_from_censored_sections i _ ad
  · intro t
    obtain ⟨B,hB⟩ := weighted_rank_uniform_bound b t cg cf
    obtain ⟨C,hC⟩ := weighted_rank_uniform_bound i t cg cf
    apply (integrable_const (B*C)).mono' ((ad t).mono ((rankCalendarFiltration (k+1) h).le t)).aestronglyMeasurable
    filter_upwards with w
    change |weightedAtRank g F b t w*weightedAtRank g F i t w|≤B*C
    rw [abs_mul]
    exact mul_le_mul (hB w) (hC w) (abs_nonneg _) ((abs_nonneg _).trans (hB w))
  · intro T
    let e := isolatedGap i
    let start := fun y => rankEntry (e.symm (y,0)) i
    let a := fun y => weightedAtRank g F b T (e.symm (y,0))
    let r := (otherPartners i:ℝ)+1
    let Z := fun y (t : NNReal) x => a y*censoredValue (afterStage 0 r (start y) g F)
      (beforeStage 0 r (start y) F) t x
    refine ⟨Z,fun y => (stage_antiderivative_martingale (otherPartners i) 0 (start y) cg df).smul (a y),?_⟩
    intro u hu
    have pos := (coordinate_law (fun j : Fin (k+1) => gapLaw (otherPartners j)) i).quasiMeasurePreserving.ae (gap_positive _)
    filter_upwards [pos] with w pw
    dsimp only [Z]
    have eq := isolated_weight_matches i u w 0 g F pw
    dsimp only at eq
    rw [show censoredValue _ _ _ _=weightedAtRank g F i u w from eq.trans (zero_add _)]
    simp only [Pi.mul_apply]
    by_cases reached : rankEntry w i≤u
    · rw [show a _=weightedAtRank g F b u w from predecessor_weight_stable prior u T hu w reached g F]
    · rw [rank_weight_zero_before_entry i u w (lt_of_not_ge reached) g F,mul_zero,mul_zero]
end GTAll.Clocks
