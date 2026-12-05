import GTAll.PrescribedMovingSlopePhysicalDrift
import GTAll.PrescribedBrownianPhysicalWallPrices
import GTAll.PrescribedBrownianCompactErrorRates
import GTAll.PrescribedUniformOriginalBrownianDrift
import GTAll.PrescribedWindowEarlySurvivalLimit
namespace GTAll.Prescribed
open Set Finset Real MeasureTheory Filter Topology GTAll.Clocks GTAll.ClockMargins GTAll.ERCenter
local instance boundedWallSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance boundedWallSeedDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Two physical walls keep the actual (possibly oscillating) signed slope.
For bounded signed slope and a fixed limiting starting height the test
processes with slopes +H and -H bound survival on the original stopped
clock for every large enough population. -/
theorem original_compact_walls_for_bounded_slopes (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (a : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (k : ℕ → ℕ)
    (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i))) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (deg : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (R x H : ℝ) (rp : 0<R) (xp : 0<x) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let P n := inputLaw (j n) (fun _ => ν n) (a n) (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)
    let Z (y : ℝ) n (z : ClockInput (j n)) (s : ℝ) := (x-y*s+s^2/2)+
      ordinaryField (j n) z.1.1 (ν n) (s*u n) (fun i => (z.2 i,z.1.2 i))/(d n*U n)
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → (∀ᶠ n in atTop,|b' n*U n|≤H) →
    ∀ ε>0,∀ η>0,∀ᶠ n in atTop,
      (P n).real {z | ∀ s∈Set.Icc 0 R,4*ε<Z H n z s}≤(P n).real (passedPhysicalHorizon (idx n) (R*u n))+η ∧
      (P n).real (passedPhysicalHorizon (idx n) (R*u n))≤(P n).real {z | ∀ s∈Set.Icc 0 R,-4*ε<Z (-H) n z s}+η := by
  intro A b' U u P Z height slope ε ep η ηp
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,deg,atoms,eventually_gt_atTop (0:ℕ)] with n h dd aa nz
    have out := h n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2
    exact ⟨out.1,out.2.1⟩
  let X := x+1
  have rates := compact_brownian_physical_error_rates (C:=|C|) (X:=X) (R:=R) d A lp ep dg sparse coef
  have half := compact_brownian_physical_error_rates (C:=|C|) (X:=X) (R:=R) d A lp (half_pos ep) dg sparse coef

  let price := 2*exponentialSquarePrice*(16*exp (4*(1:ℝ)))^2
  have cost := (rates.1.const_mul price).add half.2.1
  rw [mul_zero,add_zero] at cost
  have bounded : ∀ᶠ n in atTop,|((a n).val:ℝ)/U n|≤X ∧ |b' n*U n|≤H := by
    filter_upwards [height.abs.eventually (gt_mem_nhds (show |x|<X by dsimp [X]; rw [abs_of_pos xp]; linarith)),slope] with n small large
    exact ⟨small.le,large⟩
  have du := physical_drift_at_actual_moving_slope c C q qp j d ν k idx dg sparse deg atoms (fun n => (a n).val)
    R X H bounded ε ep
  have early := (brownian_scales lp dg sparse coef).2.2.1.const_mul R
  rw [mul_zero] at early
  have below : x<X := by dsimp only [X]; linarith
  filter_upwards [deg,atoms,coef,du,height.eventually (gt_mem_nhds below),height.eventually (lt_mem_nhds xp),
    dg.eventually_gt_atTop 0,dg.eventually_ge_atTop (C^2),eventually_gt_atTop (0:ℕ),early.eventually (gt_mem_nhds zero_lt_one),
    rates.2.2.eventually (gt_mem_nhds (half_pos ep)),cost.eventually (gt_mem_nhds ηp),slope,height.eventually (Metric.ball_mem_nhds _ ep)]
    with n dd aa cc drift room non dp thick nz short seed err signed close
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have un := brownian_units np ((mul_pos lp (sq_pos_of_pos dp)).trans_le cc.1)
  have ap : 0<(a n).val := by
    have pos := (lt_div_iff₀ un.1).mp non
    exact_mod_cast (show 0<((a n).val:ℝ) by simpa only [zero_mul] using pos)
  have ax := (div_lt_iff₀ un.1).mp room
  have wd (i) : |(j n i:ℝ)-d n|≤|C| * sqrt (d n) :=
    (dd.2.2 i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _))
  have cg := sqrt_le_sqrt thick
  rw [sqrt_sq_eq_abs] at cg
  have band := (mul_le_mul_of_nonneg_right cg (sqrt_nonneg _)).trans_eq (mul_self_sqrt dp.le)
  have maxj (i) : (j n i:ℝ)≤2*d n := by linarith only [(abs_le.mp (wd i)).2,band]
  have thin : (ν n).real {1}*d n≤1 := by
    rw [aa.2.1,div_mul_cancel₀ _ dp.ne']; exact sub_le_self _ (div_nonneg cp.le dp.le)
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,dd.1 i⟩⟩⟩
  let r := R*u n
  have rr : 0≤r := mul_nonneg rp.le un.2.1.le
  let D := |C| * sqrt (d n)+6*d n*r+4*(d n)^3*r^2
  have Dn : 0≤D := by dsimp only [D]; positivity
  have sm : 2*((a n).val:ℝ)*D/(d n*U n)<ε/2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ax.le (by norm_num : (0:ℝ)≤2)) Dn)
      (mul_pos dp un.1).le) (by simpa only [mul_assoc,D,r,U,u] using seed)
  let ha : (a n).val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt
  have walls := original_brownian_stopped_wall_prices (j n) (idx n) (ν n) aa.1 (a n) ha ap dd.1 dp maxj wd thin
    rp.le un.2.1 (mul_pos dp un.1) ep short.le (fun s => ((a n).val:ℝ)/U n-(b' n*U n)*s+s^2/2) sm drift
  have mass := (prescribed_original_clock_drift nz (j n) (idx n) dp dd.2.1 (ν n) (a n) (le_refl (0:ℝ))).1
  have pay : price*((endCount (k n):ℝ)*r+1)/(ε*(d n*U n))^2+1024*n*(d n+(d n)^4*r)*r/(ε/2*(d n*U n))^2≤η := by
    rw [mass,mul_div_assoc]
    exact err.le
  let Y (z : ClockInput (j n)) (s : ℝ) :=
    (((a n).val:ℝ)/U n-(b' n*U n)*s+s^2/2)+ordinaryField (j n) z.1.1 (ν n) (s*u n) (fun i => (z.2 i,z.1.2 i))/(d n*U n)
  have lo : {z | ∀ s∈Set.Icc 0 R,4*ε<Z H n z s}⊆{z | ∀ s∈Set.Icc 0 R,3*ε<Y z s} := by
    intro z ok s hs
    have right := mul_le_mul_of_nonneg_right (abs_le.mp signed).2 hs.1
    have gap := ok s hs
    change dist (((a n).val:ℝ)/U n) x<ε at close
    rw [Real.dist_eq,abs_lt] at close
    dsimp only [Z] at gap
    dsimp only [Y]
    linarith only [gap,right,close.1]
  have hi : {z | ∀ s∈Set.Icc 0 R,-3*ε<Y z s}⊆{z | ∀ s∈Set.Icc 0 R,-4*ε<Z (-H) n z s} := by
    intro z ok s hs
    have left := mul_le_mul_of_nonneg_right (abs_le.mp signed).1 hs.1
    have gap := ok s hs
    change dist (((a n).val:ℝ)/U n) x<ε at close
    rw [Real.dist_eq,abs_lt] at close
    dsimp only [Y] at gap
    dsimp only [Z]
    linarith only [gap,left,close.2]
  have lower := (measureReal_mono (μ:=P n) lo).trans (walls.1.trans (add_le_add_left pay _))
  have upper := walls.2.trans ((add_le_add_left pay _).trans (add_le_add_right (measureReal_mono (μ:=P n) hi) _))
  simpa only [passedPhysicalHorizon,dif_pos (inferInstance : Nonempty (Fin (endCount (k n))))] using And.intro lower upper
end GTAll.Prescribed
