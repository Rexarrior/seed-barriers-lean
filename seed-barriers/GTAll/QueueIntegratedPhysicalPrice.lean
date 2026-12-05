import GTAll.QueueProfilePresentation
import GTAll.QueueProfileIntegrable
import GTAll.QueueOrdinaryComplement
import GTAll.QueuePayEnvironment

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Path GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
local instance integratedQueueFiniteSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance integratedQueueFiniteDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] frozenQueueStatistic ordinaryPower ordinaryBlock

set_option maxHeartbeats 1000000 in
/-- Integrate the physical supremum price over the actual revealed thresholds
and induced graph, preserving the measurable seed choice and the full orders
of each of the five costs. Only the separately proved integrated qc-profile
bound is used on its original measure. -/
theorem integrated_physical_queue_price (n N f : ℕ) (nz : 0<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {c d B w : ℝ} (cp : 0<c) (d1 : 1≤d) (b1 : 1≤B) (wp : 0<w) (edge : d/n<1)
    (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (G : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool))) (rows : (f:ℝ)≤B*n/d^4) :
    let Ω := (Fin n → ℕ) × (Address N (Fin n) → Bool)
    let μ := coin (d/n) edge.le
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
    let H (z : Ω) := (graph z.2).induce {v | z.1 v=1}
    let K (z : Ω) := k z.1 (H z)
    let X (z : Ω) := frozenQueueStatistic z.1 (H z) (o z.1 (H z)) f (K z) (kn _ _) w (d/n) edge
    let F (z : Ω) := ∫ S,running (profileError (ordinaryBlock z.1 (H z)) (d/n) ((K z:ℝ)/n) S) f
      ∂seeds (K z) (by simpa only [Fintype.card_fin] using kn z.1 (H z))
    let C₁ := B+2*B^2+2
    let A := C₁+1
    let Δ := (2*A+(A+B+3*B^2+B^3))/2
    let R := ⌈C₁*(n/d^3)⌉₊
    R≤n → (R:ℝ)≤A*n/d^3 →
    (∀ z∈G,(∀ v,0<z.1 v) ∧ |d*(1-(Fintype.card (Ordinary z.1):ℝ)*(d/n))-c|≤c/8 ∧
      ordinaryPower (H z) 2≤B*n ∧ ordinaryPower (H z) 3≤B*n*d^2 ∧ (K z:ℝ)≤B*n/d^4) →
    ∀ m,(∫ z in G,F z ∂P)≤m →
    (∫ z in G,X z ∂P)≤17*B^2*(d^5/n)+
      (B*sqrt n/d^2+(4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)+(Δ/d)*m)/w := by
  let Ω := (Fin n → ℕ) × (Address N (Fin n) → Bool)
  let μ := coin (d/n) edge.le
  let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
  let H (z : Ω) := (graph z.2).induce {v | z.1 v=1}
  let K (z : Ω) := k z.1 (H z)
  let X (z : Ω) := frozenQueueStatistic z.1 (H z) (o z.1 (H z)) f (K z) (kn _ _) w (d/n) edge
  let F (z : Ω) := ∫ S,running (profileError (ordinaryBlock z.1 (H z)) (d/n) ((K z:ℝ)/n) S) f
    ∂seeds (K z) (by simpa only [Fintype.card_fin] using kn z.1 (H z))
  let C₁ := B+2*B^2+2
  let A := C₁+1
  let Δ := (2*A+(A+B+3*B^2+B^3))/2
  let R := ⌈C₁*(n/d^3)⌉₊
  let a := B*sqrt n/d^2+(4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_one.trans_le d1
  have bn := zero_le_one.trans b1
  have an : 0≤A := by dsimp [A,C₁]; positivity
  have dn : 0≤Δ/d := by dsimp only [Δ]; positivity
  have price : 0≤a := by dsimp only [a]; positivity
  dsimp only
  intro room rank bands m profile
  have ix : IntegrableOn X G P := by as_aux_lemma =>
    apply (integrable_const (μ:=P.restrict G) (1:ℝ)).mono' (measurable_of_countable X).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    have b := frozen_queue_statistic_range z.1 (H z) (o z.1 (H z)) f (K z) (kn _ _) wp edge
    exact (Real.norm_of_nonneg b.1).le.trans b.2
  have iy : IntegrableOn F G P := by as_aux_lemma =>
    have ih := integrable_physical_profile_on_band n N f nz P K (fun z => kn z.1 (H z)) G dp bn edge.le rows
    apply ih
    intro z hz
    obtain ⟨_,_,two,three,budget⟩ := bands z hz
    exact ⟨(div_le_iff₀ np).mpr (budget.trans_eq (by ring)),two,three⟩
  change (∫ z in G,X z ∂P) ≤ 17*B^2*(d^5/n)+(a+(Δ/d)*m)/w
  change (∫ z in G,F z ∂P) ≤ m at profile
  apply integrate_queue_environment P G MeasurableSet.of_discrete X F (t:=17*B^2*(d^5/n)) (a:=a) (b:=Δ/d) (m:=m) wp (by positivity) price dn ix iy _ profile
  intro z hz
  obtain ⟨pos,slack,two,three,budget⟩ := bands z hz
  let ord := o z.1 (H z)
  have pop := (outside_complement_from_slack z.1 pos cp dp np slack).2
  have more : (n:ℝ)/d≤B*n/d := div_le_div_of_nonneg_right
    (le_mul_of_one_le_left np.le b1) dp.le
  change frozenQueueStatistic z.1 (H z) ord f (K z) (kn z.1 (H z)) w (d/n) edge ≤ 17*B^2*(d^5/n)+(a+(Δ/d)*F z)/w
  apply (native_statistic_price z.1 (H z) ord f (K z) (kn z.1 (H z)) np d1 bn wp edge
    two three rows budget room rank (pop.trans more)).trans_eq
  apply congrArg (fun cost : ℝ => 17*B^2*(d^5/n)+(a+(Δ/d)*cost)/w)
  apply component_profile_presentations

end GTAll.Service
