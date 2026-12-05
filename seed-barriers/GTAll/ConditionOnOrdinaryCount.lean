import GTAll.OrdinaryLogCutoff
import Mathlib.Probability.ConditionalProbability

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical

/-- For every count atom, a uniform upper bound on its label fibers
    remains valid under the actual conditional joint law. A null count
    atom has zero conditional measure by mathlib's convention. -/
theorem conditioned_product_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set X) (mA : MeasurableSet A) (D : Set (X × Y)) (mD : MeasurableSet D)
    {c : ℝ} (nc : 0≤c) (each : ∀ x∈A,Q.real (Prod.mk x ⁻¹' D)≤c) :
    (cond (P.prod Q) (A ×ˢ Set.univ)).real D ≤ c := by
  let M := P.prod Q
  let C := ENNReal.ofReal c
  have mS : MeasurableSet (A ×ˢ (Set.univ : Set Y)) := mA.prod MeasurableSet.univ
  have fiber (x) : Q (Prod.mk x ⁻¹' ((A ×ˢ (Set.univ : Set Y))∩D))≤A.indicator (fun _ => C) x := by
    by_cases h : x∈A
    · have id : (Prod.mk x ⁻¹' ((A ×ˢ (Set.univ : Set Y))∩D))=Prod.mk x ⁻¹' D := by
        ext y; simp [h]
      rw [id,Set.indicator_of_mem h]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nc).mpr (each x h)
    · have id : (Prod.mk x ⁻¹' ((A ×ˢ (Set.univ : Set Y))∩D))=∅ := by
        ext y; simp [h]
      rw [id,measure_empty]; exact bot_le
  have value : M (A ×ˢ (Set.univ : Set Y))=P A := by simp only [M,Measure.prod_prod,measure_univ,mul_one]
  have common : M ((A ×ˢ (Set.univ : Set Y))∩D)≤C*P A := by
    rw [show M=P.prod Q from rfl,Measure.prod_apply (mS.inter mD),←lintegral_indicator_const mA C]
    exact lintegral_mono fiber
  change ((cond M (A ×ˢ (Set.univ : Set Y))) D).toReal≤c
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nc).mp
  rw [cond_apply mS,value]
  calc
    _ ≤ (P A)⁻¹*(C*P A) := mul_le_mul_left' common _
    _ = C*((P A)⁻¹*P A) := by ac_rfl
    _ ≤ C*1 := mul_le_mul_left' (ENNReal.inv_mul_le_one _) _
    _ = _ := mul_one _

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Polynomial tail from the manuscript under conditioning precisely on
    the NUMBER m of threshold-one vertices in the original joint law.
    Includes the conversion from every frozen labeling and the real cutoff. -/
theorem conditional_largest_ordinary (j n m : ℕ) (hn : 1≤n) (count : m≤n)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (μ : Measure Bool) [IsProbabilityMeasure μ] {A a d : ℝ}
    (ap : 0<a) (dp : 0<d) (gap : a/d≤1-m*μ.real {true})
    (enough : 2≤(4*(A+1)/a^2)*d^2*Real.log n) :
    let P := (Measure.pi (fun _ : V => ν)).prod (Measure.pi (fun _ : Address j V => μ))
    let observed := {R : V → ℕ | Fintype.card (Ordinary R)=m}
    let G (x : (V → ℕ) × (Address j V → Bool)) := (graph x.2).induce {v | x.1 v=1}
    let cap := (4*(A+1)/a^2)*d^2*Real.log n
    (cond P (observed ×ˢ Set.univ)).real {x | ∃ u : Ordinary x.1,cap<(ordinaryRootSize (G x) u:ℝ)}≤2*(n:ℝ)^(-A) := by
  let P := Measure.pi (fun _ : V => ν)
  let Q := Measure.pi (fun _ : Address j V => μ)
  let observed := {R : V → ℕ | Fintype.card (Ordinary R)=m}
  let cap := (4*(A+1)/a^2)*d^2*Real.log n
  let D := {x : (V → ℕ) × (Address j V → Bool) | ∃ u : Ordinary x.1,cap<(ordinaryRootSize ((graph x.2).induce {v | x.1 v=1}) u:ℝ)}
  apply conditioned_product_bound P Q observed MeasurableSet.of_discrete D MeasurableSet.of_discrete (by positivity)
  intro R hR
  change Fintype.card (Ordinary R)=m at hR
  apply ordinary_log_cutoff j n hn R μ ap dp (by simpa only [hR] using count) _ enough
  simpa only [hR] using gap

end GTAll.Quenched
