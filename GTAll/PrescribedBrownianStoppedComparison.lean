import GTAll.PrescribedWindowExtinctionDecomposition
import GTAll.PhysicalSigns
namespace GTAll.ClockMargins
open Finset Set MeasureTheory GTAll.Clocks GTAll.ClockQueue
local instance brownStopSeedMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance brownStopSeedDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Finite Brownian comparison on the original stopped queue. The only
error variables are the stopped free-end, the seed and row remainder,
and the deterministic drift, all before or at actual extinction. -/
theorem original_brownian_stopped_comparison {n k : ℕ} [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (jp : ∀ i,0<j i)
    (R u σ ε : ℝ) (up : 0<u) (sp : 0<σ) (g : ℝ → ℝ) :
    let P := inputLaw j (fun _ => ν) a ha
    let A (z : ClockInput j) (s : ℝ) := g s+ordinaryField j z.1.1 ν (s*u) (fun i => (z.2 i,z.1.2 i))/σ
    let Y (z : ClockInput j) (s : ℝ) := residualField j z.1.1 ν (s*u) (fun i => (z.2 i,z.1.2 i))-
      (inactiveProfile j (fun _ => ν) z.1.1 (s*u)-meanProfile j (fun _ => ν) a (s*u))
    let drift (s : ℝ) := testDrift (k:=k) j (fun _ => ν) a (s*u)/σ
    let bad := {z | ∃ s∈Icc 0 R,s*u≤stopped idx z ∧
      (ε≤|originalFreeDeviation idx z (s*u)/σ| ∨ ε≤|Y z s/σ| ∨ ε≤|drift s-g s|)}
    let top := {z | ∀ s∈Icc 0 R,3*ε<A z s}
    let bottom := {z | ∀ s∈Icc 0 R,-3*ε<A z s}
    let pass := {z | R*u<stopped idx z}
    P.real top≤P.real pass+P.real bad ∧ P.real pass≤P.real bottom+P.real bad := by
  intro P A Y drift bad top bottom pass
  have obs := (sample_signs j idx (fun _ => ν) a ha ap jp).and (original_queue_four_errors j idx ν zero a ha)
  have inc : ∀ᵐ z ∂P,z∉bad → (z∈top → z∈pass) ∧ (z∈pass → z∈bottom) := by
    filter_upwards [obs] with z facts
    intro small
    have approx (s : ℝ) (hs : s∈Icc 0 R) (reached : s*u≤stopped idx z) :
        |sampleQueue idx z (s*u)/σ-A z s|<3*ε := by
      have no (large : ε≤|originalFreeDeviation idx z (s*u)/σ| ∨ ε≤|Y z s/σ| ∨ ε≤|drift s-g s|) : False :=
        small ⟨s,hs,reached,large⟩
      have f := abs_lt.mp (lt_of_not_ge (fun h => no (Or.inl h)))
      have y := abs_lt.mp (lt_of_not_ge (fun h => no (Or.inr (Or.inl h))))
      have d := abs_lt.mp (lt_of_not_ge (fun h => no (Or.inr (Or.inr h))))
      have eq : sampleQueue idx z (s*u)/σ-A z s=
          (originalFreeDeviation idx z (s*u)/σ+Y z s/σ)+(drift s-g s) := by
        dsimp only [A,Y,drift]
        linear_combination (1/σ)*(facts.2 (s*u))
      rw [eq,abs_lt]
      constructor <;> linarith only [f.1,f.2,y.1,y.2,d.1,d.2]
    constructor
    · intro yes
      by_contra no
      have stop : stopped idx z≤R*u := le_of_not_gt no
      let s := stopped idx z/u
      have hs : s∈Icc 0 R := ⟨div_nonneg facts.1.1.le up.le,(div_le_iff₀ up).mpr stop⟩
      have eq : s*u=stopped idx z := div_mul_cancel₀ _ up.ne'
      have close := (abs_lt.mp (approx s hs eq.le)).1
      rw [eq,facts.1.2.2] at close
      have above := yes s hs
      have neg : (-1:ℝ)/σ≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) sp.le
      have impossible : -(3*ε)< -A z s := close.trans_le (by simpa only [zero_sub] using sub_le_sub_right neg (A z s))
      exact (not_lt_of_ge (neg_le_neg above.le)) impossible
    · intro yes s hs
      have prior : s*u<stopped idx z := (mul_le_mul_of_nonneg_right hs.2 up.le).trans_lt yes
      have non := div_nonneg (facts.1.2.1 (s*u) (mul_nonneg hs.1 up.le) prior) sp.le
      have close := (abs_lt.mp (approx s hs prior.le)).2
      change -3*ε<A z s
      simpa only [neg_mul] using neg_lt.mp ((by simpa only [zero_sub] using sub_le_sub_right non (A z s) : -A z s≤sampleQueue idx z (s*u)/σ-A z s).trans_lt close)
  have cover {E F : Set (ClockInput j)} (h : ∀ᵐ z ∂P,z∉bad → z∈E → z∈F) : P.real E≤P.real F+P.real bad := by
    apply le_trans _ (measureReal_union_le F bad)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with z hz
    intro inE
    by_cases badZ : z∈bad
    · exact Or.inr badZ
    · exact Or.inl (hz badZ inE)
  exact ⟨cover (inc.mono (fun _ h z => (h z).1)),cover (inc.mono (fun _ h z => (h z).2))⟩
end GTAll.ClockMargins
