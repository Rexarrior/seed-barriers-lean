import GTAll.ReferencePhysicalMaskAssembly
import GTAll.PhysicalSigns

namespace GTAll.Service
open MeasureTheory Finset Real GTAll.Quenched GTAll.Clocks GTAll.Path
open Classical
local instance frozenMaskSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance frozenMaskSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance (priority := 2000) frozenMaskFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] manuscriptDeadlineMask ordinaryPower ordinaryBlock
set_option maxHeartbeats 800000

/-- Conditional failure of the manuscript mask on a fixed observed
environment, under its actual exact-cardinality seed distribution. Only
the two still random tests are charged. Equality at a threshold passes. -/
theorem original_frozen_mask_failure {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (k : ℕ) (kn : k≤n) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d c q B C_A a₀ C C_m kH : ℝ) :
    let p := d/n
    let ℓ := log n
    let h₀ := B*n/d^4
    let A₀ := h₀/ℓ^5
    let L := univ.filter (fun v => 2≤r v)
    let M₁ := ((univ.filter (fun v => r v=1)).card:ℝ)
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using kn)
    H∈earlyEnvironmentGate r c d q C_A →
    |M₁-n*((1-c/d)/d)|≤a₀*n/(C*d^2*ℓ^2) → |ordinaryPower H 2/n-1/c|≤a₀/ℓ^2 →
    |M₂/(n*q)-1|≤a₀/ℓ^2 → |(k:ℝ)-kH|≤A₀/C_m →
    σ.real {S | ¬manuscriptDeadlineMask (M S) (order S) c d q B C_A a₀ C C_m kH}≤
      σ.real {S | A₀/C_m≤|((L∩S).card:ℝ)-(k:ℝ)*L.card/n|}+
      σ.real {S | d*A₀/C_m≤running (profileError (ordinaryBlock r H) p ((k:ℝ)/n) S) ⌊h₀⌋₊} := by
  classical
  intro p ℓ h₀ A₀ L M₁ M₂ M order σ gate l₁ sus l₂ center
  let D : Set (Finset (Fin n)) := {S : Finset (Fin n) | A₀/C_m≤|((L∩S).card:ℝ)-(k:ℝ)*L.card/n|}
  let F : Set (Finset (Fin n)) := {S : Finset (Fin n) | d*A₀/C_m≤running (profileError (ordinaryBlock r H) p ((k:ℝ)/n) S) ⌊h₀⌋₊}
  let bad : Set (Finset (Fin n)) := {S : Finset (Fin n) | ¬manuscriptDeadlineMask (M S) (order S) c d q B C_A a₀ C C_m kH}
  have incl : bad≤ᵐ[σ] (D∪F : Set (Finset (Fin n))) := by
    filter_upwards [GTAll.ClockMargins.seeds_card_ae (V:=Fin n) k (by simpa only [Fintype.card_fin] using kn)] with S size
    intro fail
    by_contra misses
    have dclean : ¬S∈D := fun h => misses (Or.inl h)
    have fclean : ¬S∈F := fun h => misses (Or.inr h)
    have out : |((L∩S).card:ℝ)-(k:ℝ)*L.card/n|≤A₀/C_m := (lt_of_not_ge dclean).le
    have prof : running (profileError (ordinaryBlock r H) p ((k:ℝ)/n) S) ⌊h₀⌋₊≤d*A₀/C_m := (lt_of_not_ge fclean).le
    apply fail
    apply actual_mask_from_observed_tests r H S ord scan walk d c q B C_A a₀ C C_m kH gate l₁ sus l₂
    · simpa only [size] using center
    · simpa only [size] using out
    · simpa only [size] using prof
  exact (ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono_ae incl)).trans (measureReal_union_le D F)
end GTAll.Service
