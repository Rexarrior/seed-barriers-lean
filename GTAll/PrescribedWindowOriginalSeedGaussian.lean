import GTAll.PrescribedWindowOriginalSeedMixture
import GTAll.PrescribedWindowActualMaxGaussian

namespace GTAll.Prescribed
open MeasureTheory Filter Topology Real Set GTAll.Clocks GTAll.GaussianLimit GTAll.ERCenter GTAll.ClockMargins

local instance fullSeedRankSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance fullSeedRankDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The original uniform prescribed seed sample together with every original
stub clock and label gives a Gaussian leading height at every true accessible
maximizer, whenever the exact seed coordinate remains bounded. -/
theorem joint_original_gaussian_at_max (c C q₀ β : ℝ) (cp : 0<c)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ) (a : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2}) :
    let g n := thresholdCDF (ν n)
    let F n := response (j n) (d n) (g n)
    let B n := b (j n) (d n) (g n)
    let A n := K (j n) (d n) (g n)
    let α n := GTAll.barrier (F n) (z n)
    let t n := B n/A n
    let w (n : ℕ) := sqrt (n*t n)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    ∀ (X : ℝ),(∀ᶠ n : ℕ in atTop,|(((a n).val:ℝ)-n*α n)/w n|≤X) → ∀ x : ℝ,
      Tendsto (fun n => (inputLaw (j n) (fun _ => ν n) (a n)
        (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)).real
        {s | -x≤ordinaryRankHeight (j n) s.1.1 ((ν n).real {1}) (z n) (d n*w n) (fun i => (s.2 i,s.1.2 i))})
        atTop (𝓝 (standardCDF x)) := by
  intro g F B A α t w mx bp strong X co x
  let h n (S : Finset (Fin n)) := ordinaryRankHeight (j n) S ((ν n).real {1}) (z n) (d n*w n)
  let E n S := (h n S) ⁻¹' Ici (-x)
  have mh n S : Measurable (h n S) := by
    unfold h ordinaryRankHeight
    apply Finset.measurable_sum
    intro i _
    have bit := (first_ordinary_hit_measurable (j n i) (GTAll.ClockMargins.clockTime (z n))).comp (show Measurable (fun w : ∀ v : Fin n,(Fin (j n v) → ℝ) × ℕ => w i) from measurable_pi_apply i)
    have realbit := (measurable_of_countable (fun b : Bool => if b then (1:ℝ) else 0)).comp bit
    exact ((realbit.sub_const _).mul_const _).div_const _
  apply original_clock_seed_limit j ν a E (fun n S => (mh n S) measurableSet_Ici)
  intro S exactSize
  have fixed := physical_ordinary_gaussian_at_max c C q₀ β cp qp βp βq β1 j d z S ν dg degrees atoms mx bp strong X
    (by simpa only [exactSize] using co) x
  apply fixed.congr'
  apply Eventually.of_forall
  intro n
  exact map_measureReal_apply (mh n (S n)) measurableSet_Ici

end GTAll.Prescribed
