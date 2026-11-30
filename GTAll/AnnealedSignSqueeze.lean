import GTAll.AnnealedMinimumSandwich
import Mathlib.MeasureTheory.Measure.Real

namespace GTAll.ERCenter
open MeasureTheory Filter Topology

/-- Comparison at both signs, allowing atoms at the tested rank and
ties of the early minimum. All three events use the same measure. -/
theorem minimum_sign_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : ℕ → Ω → ℝ) (Z : Ω → ℝ) (M : ℕ) (x w ε : ℝ) (wp : 0<w) (ep : 0<ε) :
    let A := {z | ∀ t≤M,0<F t z}
    let B := {z | ¬∃ j≤M,(∀ t≤M,F j z≤F t z) ∧ |F j z-(x*w+Z z)|≤ε*w}
    let H (y : ℝ) := {z | -y≤Z z/w}
    P.real (H (x-2*ε))≤P.real A+P.real B ∧ P.real A≤P.real (H (x+ε))+P.real B := by
  intro A B H
  constructor
  · apply (measureReal_mono (μ:=P) (s₂:=(A∪B)) ?_).trans (measureReal_union_le _ _)
    intro z hz
    by_cases bad : z∈B
    · exact Or.inr bad
    · apply Or.inl
      obtain ⟨j,jh,best,diff⟩ := Classical.not_not.mp bad
      have noise := (le_div_iff₀ wp).mp (show -(x-2*ε)≤Z z/w from hz)
      intro t ht
      apply lt_of_lt_of_le _ (best t ht)
      nlinarith only [(abs_le.mp diff).1,noise,mul_pos ep wp]
  · apply (measureReal_mono (μ:=P) (s₂:=(H (x+ε)∪B)) ?_).trans (measureReal_union_le _ _)
    intro z hz
    by_cases bad : z∈B
    · exact Or.inr bad
    · apply Or.inl
      obtain ⟨j,jh,_,diff⟩ := Classical.not_not.mp bad
      apply (le_div_iff₀ wp).mpr
      nlinarith only [(abs_le.mp diff).2,hz j jh]

/-- A two-sided probability sandwich with arbitrary fixed shifts yields
the CDF value at a continuity point. -/
theorem continuous_sign_limit (A : ℕ → ℝ) (H B : ℝ → ℕ → ℝ) (G : ℝ → ℝ) (x : ℝ)
    (cont : ContinuousAt G x)
    (tail : ∀ y,Tendsto (H y) atTop (𝓝 (G y)))
    (bad : ∀ ε : ℝ,0<ε → Tendsto (B ε) atTop (𝓝 0))
    (sand : ∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,
      H (x-2*ε) n≤A n+B ε n ∧ A n≤H (x+ε) n+B ε n) :
    Tendsto A atTop (𝓝 (G x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨δ,dp,near⟩ := Metric.continuousAt_iff.mp cont (G x-a) (sub_pos.mpr ha)
    let ε := δ/4
    have ep : 0<ε := by dsimp [ε]; positivity
    have close : dist (x-2*ε) x<δ := by rw [Real.dist_eq]; dsimp [ε]; rw [show x-2*(δ/4)-x= -(δ/2) by ring,abs_neg,abs_of_nonneg (by positivity)]; linarith
    have value := near close
    rw [Real.dist_eq] at value
    have lo : a<G (x-2*ε) := by linarith only [(abs_lt.mp value).1]
    have lim := (tail (x-2*ε)).sub (bad ε ep)
    rw [sub_zero] at lim
    filter_upwards [lim.eventually (lt_mem_nhds lo),sand ε ep] with n h incl
    linarith only [incl.1,show a<H (x-2*ε) n-B ε n from h]
  · intro b hb
    obtain ⟨δ,dp,near⟩ := Metric.continuousAt_iff.mp cont (b-G x) (sub_pos.mpr hb)
    let ε := δ/4
    have ep : 0<ε := by dsimp [ε]; positivity
    have close : dist (x+ε) x<δ := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos ep]; dsimp [ε]; linarith
    have value := near close
    rw [Real.dist_eq] at value
    have hi : G (x+ε)<b := by linarith only [(abs_lt.mp value).2]
    have lim := (tail (x+ε)).add (bad ε ep)
    rw [add_zero] at lim
    filter_upwards [lim.eventually (gt_mem_nhds hi),sand ε ep] with n h incl
    exact incl.2.trans_lt h

end GTAll.ERCenter
