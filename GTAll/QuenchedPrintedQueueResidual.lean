import GTAll.QuenchedObservedQueueResidualMean
import GTAll.QuenchedGatedEnvironmentMarkov
import GTAll.QuenchedPrintedQueueAdmission
namespace GTAll.Service
open Finset Set Filter Topology Real MeasureTheory GTAll.ERCenter GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path
open GTAll.Rows
open Classical
attribute [local irreducible] ordinaryPower

/-- The truncated original queue residual vanishes in environment probability
at the deterministic printed seed budget, with arbitrary frozen service orders.
The entrance conditions and the measure of their complement are derived
from the original threshold and edge laws. -/
theorem printed_frozen_queue_residual_vanishes {d : ℕ → ℝ} (c qmin L B κ x : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (o : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H) :
    let P := referenceEnvironmentLaw ν μ
    let q n := (ν n).real {2}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let g n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let k n (_r : Fin n → ℕ) (_H : SimpleGraph (Ordinary _r)) := min ⌊center n+x*w n⌋₊ n
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let X (i : EnvironmentPoint) := if hp : d i.1/i.1<1 then
      frozenQueueStatistic i.2.1 (H i) (o i.1 i.2.1 (H i)) ⌊B*i.1/(d i.1)^4⌋₊ (k i.1 i.2.1 (H i)) (min_le_right _ _) (w i.1) (d i.1/i.1) hp else 0
    Tendsto X (environmentFilter P) (𝓝 0) := by
  intro P q w g center k H X
  let C := c^2/qmin+(|x|+1)
  let A (n : ℕ) := {z : ReferenceInput n | (∀ v,0<z.1 v) ∧ |d n*(1-(Fintype.card (Ordinary z.1):ℝ)*(d n/n))-c|≤c/8 ∧
    ordinaryPower (H ⟨n,z⟩) 2≤2*n/c ∧ ordinaryPower (H ⟨n,z⟩) 3≤2*n*(d n)^2/c^3 ∧
    (k n z.1 (H ⟨n,z⟩):ℝ)≤C*n/(d n)^4}
  have gate : ∀ᶠ i : EnvironmentPoint in environmentFilter P,i.2∈A i.1 :=
    printed_budget_queue_admission c qmin L B κ x cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge
  have qr : ∀ᶠ n in atTop,0<q n ∧ q n≤1 := atoms.mono fun _ h => ⟨qp.trans_le h.2.2,measureReal_le_one⟩
  have pr := original_queue_residual_gate_integral cp Bp (show 0≤C by dsimp only [C]; positivity)
    pos lower upper ν μ edge qr k (fun _ _ _ => min_le_right _ _) o A (.of_forall (fun _ _ hz => hz))
  have rng (i : EnvironmentPoint) : X i∈Icc (0:ℝ) 1 := by
    dsimp only [X]
    split
    · rename_i edge'
      by_cases wp : 0<w i.1
      · exact frozen_queue_statistic_range _ _ _ _ _ _ wp edge'
      · have zero : w i.1=0 := le_antisymm (le_of_not_gt wp) (sqrt_nonneg _)
        simp only [frozenQueueStatistic,zero,div_zero,min_eq_right zero_le_one,integral_zero,Set.mem_Icc,le_refl,zero_le_one,and_self]
    · exact ⟨le_rfl,zero_le_one⟩
  apply observed_nonnegative_gate_limit P A (fun n => (A n).to_countable.measurableSet) X
    (fun n z _ => (rng ⟨n,z⟩).1) _ gate pr
  intro n
  apply Integrable.integrableOn
  exact (integrable_const (μ:=P n) (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall (fun z => (Real.norm_of_nonneg (rng ⟨n,z⟩).1).le.trans (rng ⟨n,z⟩).2))
end GTAll.Service
