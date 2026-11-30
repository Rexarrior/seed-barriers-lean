import GTAll.PrescribedOriginalBrownianSurvivalWalls
import GTAll.PrescribedRandomSeedDriftedMinimum
import GTAll.PrescribedCompactWallContinuity
import GTAll.PrescribedBrownianWallPassage

namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.ClockMargins GTAll.ERCenter
local instance originalCompactSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance originalCompactSeedDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Equation (pw-compact) for the actual stopped clock input and uniform
exact seeds. The Brownian assumptions are coordinate laws, independent
increments, and continuous paths. No assumption concerns a minimum. -/
theorem original_brownian_compact_survival (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (a : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (k : ℕ → ℕ)
    (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i))) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q] (B : ℝ → W → ℝ)
    (bm : ∀ t,Measurable (B t)) (R x ℓ : ℝ) (rp : 0<R) (xp : 0<x)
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
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → Tendsto (fun n => b' n*U n) atTop (𝓝 ℓ) →
    Tendsto (fun n => (P n).real (passedPhysicalHorizon (idx n) (R*u n))) atTop
      (𝓝 (Q.real {ω | 0<sInf ((fun s => x+B s ω-ℓ*s+s^2/2) '' Icc 0 R)})) := by
  intro A b' U u P height slope
  let f (ω : W) (s : ℝ) := B s ω-ℓ*s+s^2/2
  let prob (y : ℝ) := Q.real {ω | 0<sInf ((fun s => y+f ω s) '' Icc 0 R)}
  let g (y s : ℝ) := y-ℓ*s+s^2/2
  have normal (ω : W) (y : ℝ) : (fun s => B s ω+g y s)=(fun s => y+f ω s) := by
    funext s; dsimp only [g,f]; ring
  have gc (y : ℝ) : Continuous (g y) := (continuous_const.sub (continuous_const.mul continuous_id)).add ((continuous_id.pow 2).div_const 2)
  have fc : ∀ᵐ ω ∂Q,ContinuousOn (f ω) (Icc 0 R) := paths.mono (fun ω h =>
    (h.1.sub (continuous_const.mul continuous_id).continuousOn).add ((continuous_id.pow 2).div_const 2).continuousOn)
  have avoid := compact_gaussian_drift_avoids_zero Q B bm (g x) rp paths (gc x).continuousOn
    (by simpa [g] using xp) gauss future
  simp_rw [normal] at avoid
  have cont : ContinuousAt prob x := compact_survival_continuous_at_shift Q f
    (fun s => ((bm s).sub_const _).add_const _) rp.le fc x avoid
  let V n (z : ClockInput (j n)) (s : ℝ) :=
    ordinaryField (j n) z.1.1 (ν n) (s*u n) (fun i => (z.2 i,z.1.2 i))/(d n*U n)
  let Z n (z : ClockInput (j n)) (s : ℝ) := g x s+V n z s
  let E (y : ℝ) (n : ℕ) := {z | 0<sInf ((fun s => g y s+V n z s) '' Icc 0 R)}
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have bound : ∀ᶠ n : ℕ in atTop,((a n).val:ℝ)≤(x+1)*U n := by
    filter_upwards [dg.eventually model,dg.eventually_gt_atTop 0,degrees,atoms,eventually_gt_atTop (0:ℕ),
      height.eventually (gt_mem_nhds (lt_add_one x))] with n h dp dd aa nz room
    have coef := (h n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2).1
    have un := brownian_units (show 0<(n:ℝ) by exact_mod_cast nz) ((mul_pos lp (sq_pos_of_pos dp)).trans_le coef)
    exact ((div_lt_iff₀ un.1).mp room).le
  have limits (y : ℝ) (yp : 0<y) : Tendsto (fun n => (P n).real (E y n)) atTop (𝓝 (prob y)) := by
    have law := original_random_seed_drifted_minimum c C q β cp qp βp βq β1 j d a ν dg sparse degrees atoms Q B bm R rp
      (g y) (gc y).continuousOn (by simpa [g] using yp) paths gauss future grid (x+1) bound
    simp_rw [normal] at law
    have reorder (n : ℕ) (z : ClockInput (j n)) : (fun s => g y s+V n z s)=
        (fun s => (d n*U n)⁻¹*ordinaryField (j n) z.1.1 (ν n) (s*u n) (fun i => (z.2 i,z.1.2 i))+g y s) := by
      funext s; dsimp only [V]; ring
    simpa only [E,reorder] using law
  have walls := original_brownian_survival_between_walls c C q β cp qp βp βq β1 j d a ν k idx dg sparse degrees atoms R x ℓ rp xp height slope
  let p (n : ℕ) := (P n).real (passedPhysicalHorizon (idx n) (R*u n))
  have out : Tendsto p atTop (𝓝 (prob x)) := by
    apply compact_survival_via_two_walls p x xp prob cont
    intro δ dp dx η ηp
    have upper := limits (x+4*δ) (by positivity)
    have lower := limits (x-3*δ) (by linarith)
    have half := half_pos ηp
    filter_upwards [upper.eventually (Metric.ball_mem_nhds _ half),lower.eventually (Metric.ball_mem_nhds _ half),
      walls δ dp (η/2) half] with n hi lo both
    have shift (b : ℝ) (z : ClockInput (j n)) :
        (fun s => Z n z s-b)=(fun s => g (x-b) s+V n z s) := by
      funext s; dsimp only [Z,g]; ring
    have low (z) (hz : z∈E (x-3*δ) n) : ∀ s∈Set.Icc 0 R,3*δ<Z n z s := by
      apply (strict_wall_minimum_bounds (Icc 0 R) (nonempty_Icc.mpr rp.le) (Z n z) (show 2*δ<3*δ by linarith)).1
      rwa [shift]
    have high (z) (hz : ∀ s∈Set.Icc 0 R,-3*δ<Z n z s) : z∈E (x+4*δ) n := by
      have result := (strict_wall_minimum_bounds (Icc 0 R) (nonempty_Icc.mpr rp.le) (Z n z) (show -4*δ< -3*δ by linarith)).2 hz
      rw [shift,show x- -4*δ=x+4*δ by ring] at result
      exact result
    have b₁ := (measureReal_mono (μ:=P n) (show E (x-3*δ) n⊆{z | ∀ s∈Set.Icc 0 R,3*δ<Z n z s} from fun {_} hz => low _ hz)).trans both.1
    have b₂ := both.2.trans (add_le_add_right (measureReal_mono (μ:=P n)
      (show {z | ∀ s∈Set.Icc 0 R,-3*δ<Z n z s}⊆E (x+4*δ) n from fun {_} hz => high _ hz)) _)
    change (P n).real (E (x-3*δ) n)≤p n+η/2 at b₁
    change p n≤(P n).real (E (x+4*δ) n)+η/2 at b₂
    change dist ((P n).real (E (x+4*δ) n)) (prob (x+4*δ))<η/2 at hi
    change dist ((P n).real (E (x-3*δ) n)) (prob (x-3*δ))<η/2 at lo
    rw [Real.dist_eq,abs_lt] at hi lo
    constructor <;> linarith only [hi.2,lo.1,b₁,b₂]
  have id (ω : W) : (fun s => x+B s ω-ℓ*s+s^2/2)=(fun s => x+f ω s) := by funext s; dsimp only [f]; ring
  simp_rw [id]
  exact out
end GTAll.Prescribed
