import GTAll.AnnealedOriginalWindow
import GTAll.SeedTrials

namespace GTAll.ERCenter
open MeasureTheory GTAll.Marks GTAll.Clocks Set
open Classical
local instance terminalSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance terminalSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Probability of target activation with only the exact-size uniform seed
set redrawn, on a specified simple graph and threshold vector. -/
noncomputable def conditionalTerminal {n : ℕ} (k : Fin (n+1)) (h : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : Fin n → ℕ) : ℝ :=
  (seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)).real
    {S | h≤(closure G r S).card}

/-- Probability of a measurable event equals the integral of its
conditional sections for independent sample coordinates. -/
theorem independent_section_probability {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [Countable B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (E : Set (A × B)) :
    (P.prod Q).real E=∫ a,Q.real {b | (a,b)∈E} ∂P := by
  have hm := E.to_countable.measurableSet
  have hI : Integrable (E.indicator (1 : A × B → ℝ)) (P.prod Q) := (integrable_const (1:ℝ)).indicator hm
  rw [←integral_indicator_one hm,integral_prod _ hI]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  let F := {b | (a,b)∈E}
  change (∫ b,E.indicator 1 (a,b) ∂Q)=Q.real F
  rw [←integral_indicator_one F.to_countable.measurableSet]
  apply integral_congr_ae
  exact .of_forall (fun b => by by_cases hx : (a,b)∈E <;> simp [F,Set.indicator_apply,hx])

/-- Both moments belong to the original simple-graph experiment. The
second event uses exactly the same graph and threshold labels for the
two independent uniform seed samples. -/
theorem original_terminal_moments {n : ℕ} (k : Fin (n+1)) (h : ℕ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let θ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let A (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := {S | h≤(closure (graph z.2) z.1 S).card}
    let q (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := conditionalTerminal k h (graph z.2) z.1
    (∫ z,q z ∂P)=(θ.prod P).real {z | z.1∈A z.2} ∧
    (∫ z,(q z)^2 ∂P)=(P.prod (θ.prod θ)).real {z | z.2.1∈A z.1 ∧ z.2.2∈A z.1} := by
  intro P θ A q
  haveI : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  constructor
  · have sw : MeasurePreserving Prod.swap (P.prod θ) (θ.prod P) := Measure.measurePreserving_swap
    let E := {z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool)) | z.1∈A z.2}
    have eq := congrArg ENNReal.toReal (sw.measure_preimage E.to_countable.measurableSet.nullMeasurableSet)
    exact (independent_section_probability P θ (Prod.swap ⁻¹' E)).symm.trans eq
  · rw [independent_section_probability]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    change (θ.real (A z))^2=(θ.prod θ).real (A z ×ˢ A z)
    rw [measureReal_prod_prod,pow_two]

end GTAll.ERCenter
