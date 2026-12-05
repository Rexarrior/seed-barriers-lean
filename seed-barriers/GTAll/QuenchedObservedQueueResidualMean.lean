import GTAll.QueueManuscriptSupremum
import GTAll.EarlyQueueRates
import GTAll.ReferenceEnvironmentData
namespace GTAll.Service
open Finset Set MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
attribute [local irreducible] frozenQueueStatistic ordinaryPower
private theorem original_bool_coin (μ : Measure Bool) [IsProbabilityMeasure μ] {p : ℝ}
    (pp : 0≤p) (p1 : p≤1) (atom : μ.real {true}=p) : μ=coin p p1 := by
  have t := atom.trans (coin_atom p pp p1 true).symm
  apply ext_iff_measureReal_singleton.mpr
  intro v
  cases v with
  | true => exact t
  | false =>
    rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext v; cases v <;> simp]
    simp only [measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one,t]

/-- On any admissible observed gate the integral of the original frozen
queue residual tends to zero. The budget and service orders can vary with
all observed threshold and ordinary graph data. The original edge law is
identified from its printed Bernoulli parameter. -/
theorem original_queue_residual_gate_integral {d q : ℕ → ℝ} {c B C₀ : ℝ} (cp : 0<c) (Bp : 0<B)
    (Kn : 0≤C₀) (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atom : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (qr : ∀ᶠ n in atTop,0<q n ∧ q n≤1)
    (k : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ n r H,k n r H≤n)
    (o : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (A : ∀ n,Set (ReferenceInput n)) :
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let X (i : EnvironmentPoint) := if edge : d i.1/i.1<1 then
      frozenQueueStatistic i.2.1 (H i) (o i.1 i.2.1 (H i)) ⌊B*i.1/(d i.1)^4⌋₊ (k i.1 i.2.1 (H i)) (kn i.1 i.2.1 (H i)) (w i.1) (d i.1/i.1) edge else 0
    (∀ᶠ n in atTop,∀ z∈A n,(∀ v,0<z.1 v) ∧ |d n*(1-(Fintype.card (Ordinary z.1):ℝ)*(d n/n))-c|≤c/8 ∧
       ordinaryPower (H ⟨n,z⟩) 2≤2*n/c ∧ ordinaryPower (H ⟨n,z⟩) 3≤2*n*(d n)^2/c^3 ∧
       (k n z.1 (H ⟨n,z⟩):ℝ)≤C₀*n/(d n)^4) →
      Tendsto (fun n => ∫ z in A n,X ⟨n,z⟩ ∂referenceEnvironmentLaw ν μ n) atTop (𝓝 0) := by
  intro H w X good
  obtain ⟨C,_,row⟩ := manuscript_frozen_queue_supremum cp Bp Kn positive lower upper
  have rate := (manuscript_queue_rate positive (qr.mono fun _ h => ⟨h.1.le,h.2⟩) lower upper).const_mul C
  rw [mul_zero] at rate
  apply squeeze_zero' _ _ rate
  · filter_upwards [row,qr,positive] with n h q0 dp
    have wp : 0<w n := sqrt_pos.mpr (div_pos (by exact_mod_cast h.1) (mul_pos q0.1 (pow_pos dp 3)))
    apply setIntegral_nonneg (Set.to_countable _).measurableSet
    intro z _
    simp only [X,dif_pos h.2.2.1]
    exact (frozen_queue_statistic_range _ _ _ _ _ _ wp h.2.2.1).1
  · filter_upwards [row,qr,atom,good] with n h q0 edge gate
    have pay := h.2.2.2 (q n) q0.1 q0.2 n (ν n) (k n) (kn n) (o n) (A n) h.2.2.1 gate
    have law := original_bool_coin (μ n) h.2.1.le h.2.2.1.le edge
    simpa only [X,dif_pos h.2.2.1,w,H,referenceEnvironmentLaw,law] using pay
end GTAll.Service
