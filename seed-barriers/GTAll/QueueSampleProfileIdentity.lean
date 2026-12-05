import GTAll.QueueGraphProfile
import GTAll.PhysicalSigns

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Path
open Classical
variable {n : ℕ}
local instance (priority := 2000) sampleProfileVertexEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance queueSampleProfileIdentitySpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueSampleProfileIdentityDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The exact-seed integral in the profile bound equals the integral of
the physical profile at the chosen budget and true time-zero configuration,
including after selection of that budget from the entire environment. -/
theorem original_sample_profile_identity (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (p : ℝ) (h k : ℕ) (hk : k≤n) :
    let μ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
    let ρ := retainedMass (1+p*ordinaryPower H 2) ((ordinaryPower H 2/n)*k) (p^2*ordinaryPower H 3)
    (∫ S,running (fun j => (j:ℝ)+expectedMass (M S) (initial (order S) ∅).seen p j-ρ j) h ∂μ)=
      ∫ S,running (profileError (ordinaryBlock r H) p ((k:ℝ)/n) S) h ∂μ := by
  apply integral_congr_ae
  filter_upwards [GTAll.ClockMargins.seeds_card_ae (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)] with S size
  apply congrArg (fun f : ℕ → ℝ => running f h)
  funext j
  simpa only [size] using physical_graph_profile r H S ord scan walk p j

end GTAll.Service
