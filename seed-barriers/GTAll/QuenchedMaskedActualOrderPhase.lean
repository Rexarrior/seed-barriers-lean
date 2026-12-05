import GTAll.QuenchedReferenceMixturePhase
import GTAll.QuenchedMaskedReferenceMean
namespace GTAll.Service
open Finset MeasureTheory ProbabilityTheory GTAll.Energy GTAll.Marks GTAll.Clocks GTAll.Quenched GTAll.Revealment GTAll.SeedCoupling GTAll.ERCenter
open Classical
attribute [local instance 2000] maskedRefFinEq
attribute [local instance] maskedRefSeedMeas maskedRefSeedDisc mixturePhaseSetSpace mixturePhaseSetDiscrete mixturePhaseOrdSpace mixturePhaseOrdDiscrete
attribute [local irreducible] physicalWord wordReferenceLaw ordinaryMass expectedMass members orderMixture fixedSeedLaw
set_option maxHeartbeats 1400000

/-- Exact-seed masked reference compared directly to the characteristic
function of the unmasked Gaussian-comparison mixture. The rejection is
measured on the ordinary space of exact seed sets used by the article. -/
theorem masked_phase_against_uniform_order_reference {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (K h : ℕ) (α p t : ℝ) (p1 : p≤1)
    (mask : Finset (Fin n) → Bool) :
    let law (S : Finset (Fin n)) := wordReferenceLaw r H S (fun _ => 0) ord scan walk K h p p1 α
    let χ S := charFun (law S : Measure ℝ) t
    let m := ∫ S : ExactSeeds n k,if mask S.val then χ S.val else 1 ∂fixedSeedLaw kn
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let seed := imageSet (prefixTemplate (⟨k,Nat.lt_succ_of_le kn⟩ : Fin (n+1)))
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using kn)
    ‖m-charFun (orderMixture U (fun π => law (seed π)) : Measure ℝ) t‖≤2*σ.real {S | mask S=false} := by
  intro law χ m U seed σ
  have ph := (masked_capped_reference_frozen_mean kn r H ord scan walk 0 K h 0 α p t p1 (fun S => mask S.val)
    true (fun _ _ => rfl)).2
  have uniform := exact_seed_characteristic_mixture kn law t
  have measured : (fixedSeedLaw kn).real {S : ExactSeeds n k | mask S.val=false}=σ.real {S | mask S=false} := by
    dsimp only [σ]
    rw [←actual_private_seed_measure kn,map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    rfl
  simp only [if_true] at ph
  rw [←uniform,←measured]
  exact ph
end GTAll.Service
