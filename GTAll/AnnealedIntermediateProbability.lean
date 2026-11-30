import GTAll.AnnealedLateClosure
import GTAll.SeedMixtureBound

namespace GTAll.ERCenter
open Finset MeasureTheory GTAll.Marks GTAll.Clocks Filter Topology Real
open Classical
local instance intermediateFinsetSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance intermediateFinsetDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The probability of an intermediate final size is bounded on the
unaugmented graph and threshold law with any independent seed law. The
auxiliary infinite post-extinction rows have been integrated out. -/
theorem intermediate_closure_probability (c q₀ L₀ κ : ℝ) (cp : 0<c) (qp : 0<q₀) (κp : 0<κ)
    (kq : κ<q₀) (large : 1+16*c/q₀<L₀/2) :
    ∃ b>0,∀ᶠ d : ℝ in atTop,∀ (n : ℕ),d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q₀≤ν.real {2} → μ.real {true}=d/n →
    ∀ (θ : Measure (Finset (Fin n))) [IsProbabilityMeasure θ],
    let T := Measure.pi (fun _ : Fin n => ν)
    let P := Measure.pi (fun _ : Address n (Fin n) => μ)
    let size (z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool))) :=
      (closure (graph z.2.2) z.2.1 z.1).card
    (θ.prod (T.prod P)).real {z | ⌈L₀*n/d^3⌉₊<size z ∧ size z<⌈κ*n⌉₊}≤2*((n:ℝ)+1)*exp (-(b*n/d^5)) := by
  obtain ⟨b,bp,bound⟩ := uniform_original_late_band c q₀ L₀ κ cp qp κp kq large
  refine ⟨b,bp,?_⟩
  filter_upwards [bound] with d valid
  intro n n5 ν μ _ _ zero first two rate θ _
  let T := Measure.pi (fun _ : Fin n => ν)
  let P := Measure.pi (fun _ : Address n (Fin n) => μ)
  let Ω := (Fin n → ℕ) × (Address n (Fin n) → Bool)
  let E (S : Finset (Fin n)) := {z : Ω | ⌈L₀*n/d^3⌉₊<(closure (graph z.2) z.1 S).card ∧ (closure (graph z.2) z.1 S).card<⌈κ*n⌉₊}
  have proj : MeasurePreserving Prod.fst (innovationLaw n (Fin n) μ) P := by
    constructor
    · exact measurable_fst
    · simp [innovationLaw,P,Measure.map_fst_prod]
  have law := (MeasurePreserving.id T).prod proj
  apply finite_mixture_bound θ (T.prod P) E
  intro S
  rw [←show (T.prod (innovationLaw n (Fin n) μ)).real (Prod.map id Prod.fst ⁻¹' E S)=(T.prod P).real (E S) from
    congrArg ENNReal.toReal (law.measure_preimage (E S).to_countable.measurableSet.nullMeasurableSet)]
  apply (measureReal_mono _).trans (valid n n5 ν μ zero first two rate S)
  intro z hz
  exact closure_between_requires_zero S z _ _ hz.1 hz.2

end GTAll.ERCenter
