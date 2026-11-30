import GTAll.PhysicalWeightedRankMartingale
namespace GTAll.Clocks
open MeasureTheory Set

theorem stage_square_antiderivative_martingale (m : ℕ) (a start : ℝ) {g F G : ℝ → ℝ}
    (cg : Continuous g) (df : ∀ u,HasDerivAt F (g u) u) (dg : ∀ u,HasDerivAt G ((g u)^2) u) :
    let r := (m:ℝ)+1
    let H := afterStage a r start g F
    let L := beforeStage a r start F
    let V := fun u => r*(G (start+u)-G start)
    Martingale (fun (t : NNReal) x => censoredValue (fun u => (H u)^2-V u)
      (fun u => (L u)^2-V u) t x) survivingClockFiltration (gapLaw m) := by
  intro r H L V
  have rp : 0<r := by dsimp [r];positivity
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun u => (df u).continuousAt
  have cv : Continuous G := continuous_iff_continuousAt.mpr fun u => (dg u).continuousAt
  have ch : Continuous (fun u => (H u)^2-V u) := by unfold H V afterStage beforeStage;fun_prop
  apply censored_balance_martingale _ _ _ ch
  intro s t st
  apply censored_gap_drift_balance rp s.coe_nonneg (show (s:ℝ)≤t from st) (fun u => (H u)^2-V u) (fun u => (L u)^2-V u) ch
  intro u
  have d := (hasDerivAt_id u).const_add start
  have dl := (hasDerivAt_const u a).sub ((((df (start+u)).comp u d).sub_const (F start)).const_mul r)
  have dv := (((dg (start+u)).comp u d).sub_const (G start)).const_mul r
  convert (dl.pow 2).sub dv using 1
  dsimp [H,L,V,afterStage,beforeStage];ring

noncomputable def negBracketAtRank {k : ℕ} (G : ℝ → ℝ) (i : Fin k) :=
  weightedAtRank (fun _ => 0) G i

theorem isolated_square_matches {k : ℕ} (i : Fin (k+1)) (t : NNReal) (w : Fin (k+1) → ℝ)
    (a : ℝ) (g F G : ℝ → ℝ) (positive : 0<w i) :
    let p := isolatedGap i w
    let start := rankEntry ((isolatedGap i).symm (p.1,0)) i
    let rate := (otherPartners i:ℝ)+1
    let V := fun u => rate*(G (start+u)-G start)
    censoredValue (fun u => (afterStage a rate start g F u)^2-V u)
      (fun u => (beforeStage a rate start F u)^2-V u) (gapAge i t p.1) p.2 =
      (a+weightedAtRank g F i t w)^2+negBracketAtRank G i t w := by
  intro p start rate V
  have first := isolated_weight_matches i t w a g F positive
  have second := isolated_weight_matches i t w 0 (fun _ => 0) G positive
  dsimp only at first second
  change _=(a+weightedAtRank g F i t w)^2+weightedAtRank (fun _ => 0) G i t w
  rw [←first,←zero_add (weightedAtRank (fun _ => (0:ℝ)) G i t w),←second]
  unfold censoredValue
  split <;> simp [V,start,p,rate,afterStage,beforeStage] <;> ring
end GTAll.Clocks
