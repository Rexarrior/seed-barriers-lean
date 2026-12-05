import GTAll.QueueGraphCutoffIdentity
import GTAll.QueueInstancePowers

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Clocks GTAll.Path
open Classical
variable {n : ℕ}
local instance (priority := 2000) queueGraphMomentFinEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The power sums of the service graph are independent of the seed sample and
its durations, and are the powers of the labelled ordinary induced graph. -/
theorem original_service_component_power (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord : List (Fin n))
    (walk : H.ConnectedComponent → Fin n → List (Fin n)) (f R j : ℕ) :
    let M := graphModel r H S delay ord walk f R none
    (∑ c : H.ConnectedComponent, ((members M c).card:ℝ)^j)=ordinaryPower H j := by
  dsimp only
  simp_rw [graph_members_ordinary_block]
  exact ordinary_power_any_enumeration r H _ j

/-- The physical sample profile is the labelled profile for every numerical
duration assignment and every exact seed budget matching the supplied set. -/
theorem physical_sample_profile_maximum (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (p : ℝ) (k f : ℕ) (hk : S.card=k) :
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let ρ (h : ℕ) := retainedMass (1+p*ordinaryPower H 2) ((ordinaryPower H 2/n)*k) (p^2*ordinaryPower H 3) h
    queueProfileMaximum M order f p ρ=running (profileError (ordinaryBlock r H) p ((k:ℝ)/n) S) f := by
  apply congrArg (fun f' : ℕ → ℝ => running f' f)
  funext h
  simpa only [hk] using physical_graph_profile r H S ord scan walk p h

end GTAll.Service
