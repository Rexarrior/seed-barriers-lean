import GTAll.WindowResidualTheorem
import GTAll.ConditionalTerminalMoments

namespace GTAll.ERCenter
open MeasureTheory GTAll.Rows GTAll.Marks GTAll.Clocks
local instance residualComparisonSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance residualComparisonDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Exact bound for replacing any lower target with a higher target, with
the two probabilities conditioned on the same threshold-labelled graph. -/
theorem original_residual_conditional_price {n : ℕ} (k : Fin (n+1)) {h l : ℕ} (hl : h≤l)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let θ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let q (u : ℕ) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := conditionalTerminal k u (graph z.2) z.1
    let size (z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool))) := (closure (graph z.2.2) z.2.1 z.1).card
    (∫ z,(q h z-q l z)^2 ∂P)≤(θ.prod P).real {z | h≤size z ∧ size z<l} := by
  intro θ P q size
  haveI : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  have val (u z) : q u z∈Set.Icc 0 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have iq (u) : Integrable (q u) P := (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (val u z).1]; exact (val u z).2)
  have ord (z) : q l z≤q h z := measureReal_mono (fun _ hi => hl.trans hi)
  have gap (z) : q h z-q l z∈Set.Icc 0 1 := ⟨sub_nonneg.mpr (ord z), by linarith only [(val h z).2,(val l z).1]⟩
  have sq (z) : (q h z-q l z)^2≤q h z-q l z := by
    rw [pow_two]; exact mul_le_of_le_one_right (gap z).1 (gap z).2
  have isq : Integrable (fun z => (q h z-q l z)^2) P := (integrable_const (1:ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact (sq z).trans (gap z).2)
  have bound := integral_mono isq ((iq h).sub (iq l)) sq
  change _ ≤ ∫ z,q h z-q l z ∂P at bound
  rw [integral_sub (iq h) (iq l),(original_terminal_moments k h ν μ).1,(original_terminal_moments k l ν μ).1] at bound
  let A (u : ℕ) := {z | u≤size z}
  have included : A l⊆A h := fun _ hz => hl.trans hz
  have diff : {z | h≤size z ∧ size z<l}=A h \ A l := by ext z; simp [A,not_le]
  rw [diff,measureReal_diff included (A l).to_countable.measurableSet]
  exact bound

end GTAll.ERCenter
