import GTAll.QueueOrdinaryLabels
import GTAll.QueueNamedPowers
import GTAll.QueueInstancePowers

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Clocks GTAll.Path
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
local instance queueProfileOnLabelsSpace : MeasurableSpace (Finset V) := ⊤
local instance queueProfileOnLabelsDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

attribute [local irreducible] ordinaryPower ordinaryBlock

/-- Conditional profile estimate using the actual labelled component sets
and the corresponding graph powers in the coefficient hypotheses. -/
theorem profile_on_ordinary_labels (r : V → ℕ) (G : SimpleGraph (Ordinary r)) [DecidableEq G.ConnectedComponent] [Fintype G.ConnectedComponent]
    (h k : ℕ) (hk : k≤Fintype.card V) (d B : ℝ) :
    let n : ℝ := Fintype.card V
    0<n → 0<d → 0≤B → d/n≤1 → (k:ℝ)/n≤B/d^4 → (h:ℝ)≤B*n/d^4 →
    ordinaryPower G 2≤B*n → ordinaryPower G 3≤B*n*d^2 →
    (∫ S,running (profileError (ordinaryBlock r G) (d/n) ((k:ℝ)/n) S) h ∂seeds k hk)≤
      B*Real.sqrt n/d+(B^3*n/d^6)/2+B^3*n/d^5+B^2/(2*d^2)+(B/d^3)^3*ordinaryPower G 4/6 := by
  exact profile_named_powers k hk (ordinaryBlock r G) (ordinary_blocks_disjoint r G) h
    (ordinary_power_any_enumeration r G _ 2) (ordinary_power_any_enumeration r G _ 3) (ordinary_power_any_enumeration r G _ 4)

end GTAll.Quenched
