import GTAll.PrescribedBrownianBoundedSlopeWalls
import GTAll.PrescribedOriginalBrownianSurvivalWalls
import GTAll.PrescribedRandomSeedDriftedMinimum
import GTAll.PrescribedCompactWallContinuity
import GTAll.PrescribedBrownianWallPassage

namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.ClockMargins GTAll.ERCenter
local instance boundedCompactSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance boundedCompactSeedDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Positive finite-height tests for the extreme-budget argument. The
original slope may oscillate between -H and H. A fixed fraction of the
height absorbs both walls, without a subsequence or rate of convergence. -/
theorem original_compact_bounded_slope_tests (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (a : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (k : ℕ → ℕ)
    (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i))) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q] (B : ℝ → W → ℝ)
    (bm : ∀ t,Measurable (B t)) (R x H : ℝ) (rp : 0<R) (xp : 0<x)
    (paths : ∀ᵐ ω ∂Q,ContinuousOn (fun t => B t ω) (Icc 0 R) ∧ B 0 ω=0)
    (gauss : ∀ h∈Set.Ioc 0 R,Q.map (B h)=gaussianReal 0 h.toNNReal)
    (future : ∀ h∈Set.Ioc 0 R,∀ (I : Type) [Fintype I] (t : I → ℝ), (∀ i,t i∈Set.Icc h R) →
      IndepFun (fun ω i => B (t i) ω-B h ω) (B h) Q)
    (grid : ∀ N : ℕ,0<N →
      let h := (R/N).toNNReal
      let v (i : Fin (N+1)) := if i=0 then 0 else h
      Q.map (fun ω (i : Fin (N+1)) => B (i.val*(R/N)) ω)=
        (Measure.pi (fun i => gaussianReal 0 (v i))).map
          (fun z (i : Fin (N+1)) => ∑ k : Fin (N+1),if k ≤ i then z k else 0)) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let P n := inputLaw (j n) (fun _ => ν n) (a n) (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)
    let p (y ℓ : ℝ) := Q.real {ω | 0<sInf ((fun s => y+B s ω-ℓ*s+s^2/2) '' Icc 0 R)}
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → (∀ᶠ n in atTop,|b' n*U n|≤H) →
    ∀ η>0,∀ᶠ n in atTop,p (x/2) H-η≤(P n).real (passedPhysicalHorizon (idx n) (R*u n)) ∧
      (P n).real (passedPhysicalHorizon (idx n) (R*u n))≤p (2*x) (-H)+η := by
  intro A b' U u P p height slope η ηp
  let g (y ℓ s : ℝ) := y-ℓ*s+s^2/2
  have gc (y ℓ : ℝ) : Continuous (g y ℓ) := (continuous_const.sub (continuous_const.mul continuous_id)).add ((continuous_id.pow 2).div_const 2)
  let V n (z : ClockInput (j n)) (s : ℝ) :=
    ordinaryField (j n) z.1.1 (ν n) (s*u n) (fun i => (z.2 i,z.1.2 i))/(d n*U n)
  let E (y ℓ : ℝ) (n : ℕ) := {z | 0<sInf ((fun s => g y ℓ s+V n z s) '' Icc 0 R)}
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have bound : ∀ᶠ n : ℕ in atTop,((a n).val:ℝ)≤(x+1)*U n := by
    filter_upwards [dg.eventually model,dg.eventually_gt_atTop 0,degrees,atoms,eventually_gt_atTop (0:ℕ),
      height.eventually (gt_mem_nhds (lt_add_one x))] with n h dp dd aa nz room
    have coef := (h n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2).1
    have un := brownian_units (show 0<(n:ℝ) by exact_mod_cast nz) ((mul_pos lp (sq_pos_of_pos dp)).trans_le coef)
    exact ((div_lt_iff₀ un.1).mp room).le
  have limits (y ℓ : ℝ) (yp : 0<y) : Tendsto (fun n => (P n).real (E y ℓ n)) atTop (𝓝 (p y ℓ)) := by
    have law := original_random_seed_drifted_minimum c C q β cp qp βp βq β1 j d a ν dg sparse degrees atoms Q B bm R rp
      (g y ℓ) (gc y ℓ).continuousOn (by simpa [g] using yp) paths gauss future grid (x+1) bound
    have normal (ω : W) : (fun s => B s ω+g y ℓ s)=(fun s => y+B s ω-ℓ*s+s^2/2) := by
      funext s; dsimp only [g]; ring
    have reorder (n : ℕ) (z : ClockInput (j n)) : (fun s => g y ℓ s+V n z s)=
      (fun s => (d n*U n)⁻¹*ordinaryField (j n) z.1.1 (ν n) (s*u n) (fun i => (z.2 i,z.1.2 i))+g y ℓ s) := by
      funext s; dsimp only [V]; ring
    simpa only [p,E,reorder,normal] using law
  let δ := x/8
  have dp : 0<δ := by dsimp only [δ]; positivity
  have wall := original_compact_walls_for_bounded_slopes c C q β cp qp βp βq β1 j d a ν k idx dg sparse degrees atoms
    R x H rp xp height slope δ dp (η/2) (half_pos ηp)
  have posL := limits (x/2) H (half_pos xp)
  have posU := limits (2*x) (-H) (by positivity)
  filter_upwards [wall,posL.eventually (Metric.ball_mem_nhds _ (half_pos ηp)),posU.eventually (Metric.ball_mem_nhds _ (half_pos ηp))]
    with n walls low high
  let Z (ℓ : ℝ) (z : ClockInput (j n)) (s : ℝ) := g x ℓ s+V n z s
  have shift (b ℓ : ℝ) (z : ClockInput (j n)) : (fun s => Z ℓ z s-b)=(fun s => g (x-b) ℓ s+V n z s) := by
    funext s; dsimp only [Z,g]; ring
  have below : E (x/2) H n⊆{z | ∀ s∈Set.Icc 0 R,4*δ<Z H z s} := by
    intro z hz
    apply (strict_wall_minimum_bounds (Icc 0 R) (nonempty_Icc.mpr rp.le) (Z H z) (show 3*δ<4*δ by linarith)).1
    rw [shift,show x-4*δ=x/2 by dsimp [δ]; ring]
    exact hz
  have above : {z | ∀ s∈Set.Icc 0 R,-4*δ<Z (-H) z s}⊆E (2*x) (-H) n := by
    intro z hz
    have h := (strict_wall_minimum_bounds (Icc 0 R) (nonempty_Icc.mpr rp.le) (Z (-H) z) (show -x< -4*δ by dsimp [δ]; linarith)).2 hz
    rw [shift,show x- -x=2*x by ring] at h
    exact h
  have lower := (measureReal_mono (μ:=P n) below).trans walls.1
  have upper := walls.2.trans (add_le_add_right (measureReal_mono (μ:=P n) above) _)
  change dist ((P n).real (E (x/2) H n)) (p (x/2) H)<η/2 at low
  change dist ((P n).real (E (2*x) (-H) n)) (p (2*x) (-H))<η/2 at high
  rw [Real.dist_eq,abs_lt] at low high
  constructor <;> linarith only [lower,upper,low.1,high.2]
end GTAll.Prescribed
