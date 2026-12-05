import GTAll.PrescribedOuterSeedMixture
import GTAll.PrescribedPhysicalDriftedMinimum
namespace GTAll.Prescribed
open Finset MeasureTheory ProbabilityTheory Filter Topology Real GTAll.Clocks GTAll.ERCenter GTAll.ClockMargins
open Classical
local instance brownianSeedPathMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance brownianSeedPathDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Outer-probability version of exact-seed mixing, using the measurable
envelope only after freezing the finite seed cell. -/
theorem original_clock_seed_outer_limit (j : ∀ n,Fin n → ℕ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (a : ∀ n,Fin (n+1)) (E : ∀ n,Finset (Fin n) → Set (∀ i,(Fin (j n i) → ℝ) × ℕ))
    (v : ℝ)
    (fixed : ∀ S : ∀ n,Finset (Fin n),(∀ n,(S n).card=(a n).val) →
      Tendsto (fun n => (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real (E n (S n))) atTop (𝓝 v)) :
    Tendsto (fun n => (inputLaw (j n) (fun _ => ν n) (a n)
        (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)).real
          {z | (fun i => (z.2 i,z.1.2 i))∈E n z.1.1}) atTop (𝓝 v) := by
  let J n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
  let U n S := toMeasurable (J n) (E n S)
  have same (n : ℕ) (S : Finset (Fin n)) : (J n).real (U n S)=(J n).real (E n S) :=
    congrArg ENNReal.toReal (measure_toMeasurable (μ:=J n) (E n S))
  have transfer := original_clock_seed_limit j ν a U (fun _ _ => measurableSet_toMeasurable ..) v
    (fun S card => (fixed S card).congr' (.of_forall (fun n => (same n (S n)).symm)))
  apply transfer.congr'
  apply Filter.Eventually.of_forall
  intro n
  let h : (a n).val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt
  apply (original_clock_seed_outer_mixture (j n) (ν n) (a n) h (U n)).trans
  apply Eq.trans _ (original_clock_seed_outer_mixture (j n) (ν n) (a n) h (E n)).symm
  exact sum_congr rfl (fun S _ => congrArg (_ * ·) (same n S))

/-- Compact persistence of the drifted ordinary field on the original
joint random graph-clock input with its own uniform exact seed sample. -/
theorem original_random_seed_drifted_minimum (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (k : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (B : ℝ → W → ℝ) (coord : ∀ t,Measurable (B t)) (R : ℝ) (rp : 0<R)
    (g : ℝ → ℝ) (gc : ContinuousOn g (Set.Icc 0 R)) (start : 0<g 0)
    (paths : ∀ᵐ ω ∂Q,ContinuousOn (fun t => B t ω) (Set.Icc 0 R) ∧ B 0 ω=0)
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
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ X : ℝ,(∀ᶠ n in atTop,((k n).val:ℝ)≤X*a n) →
    let F (n : ℕ) (z : ClockInput (j n)) (s : ℝ) :=
      (d n*a n)⁻¹*ordinaryField (j n) z.1.1 (ν n) (s*u n) (fun i => (z.2 i,z.1.2 i))+g s
    Tendsto (fun n => (inputLaw (j n) (fun _ => ν n) (k n)
      (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (k n).isLt)).real {z | 0<sInf (F n z '' Set.Icc 0 R)})
      atTop (𝓝 (Q.real {ω | 0<sInf ((fun t => B t ω+g t) '' Set.Icc 0 R)})) := by
  intro A a u X cap F
  let E (n : ℕ) (S : Finset (Fin n)) :=
    {z : ∀ i,(Fin (j n i) → ℝ)×ℕ | 0<sInf ((fun s => (d n*a n)⁻¹*ordinaryField (j n) S (ν n) (s*u n) z+g s) '' Set.Icc 0 R)}
  apply original_clock_seed_outer_limit j ν k E
  intro S card
  have bound : ∀ᶠ n in atTop,((S n).card:ℝ)≤X*a n := cap.mono (fun n h => by simpa only [card n] using h)
  exact original_drifted_clock_minimum c C q β cp qp βp βq β1 j d S ν dg growth degrees atoms Q B coord R rp
    g gc start paths gauss future grid X bound
end GTAll.Prescribed
