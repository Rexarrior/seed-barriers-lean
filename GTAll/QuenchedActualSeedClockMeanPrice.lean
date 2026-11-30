import GTAll.QuenchedCappedPhaseMeanStatistics
import GTAll.QuenchedPhysicalClockMeanPrice
import GTAll.QuenchedSeedClockPhaseAggregation
import GTAll.OriginalPhaseEnergy
namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Quenched GTAll.Revealment GTAll.Clocks
open Classical
attribute [local irreducible] physicalWord originalField expectedMass ordinaryMass fixedSeedLaw
local instance (priority := 2000) seedPhaseFinEq {n : ℕ} : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance seedClockMeas {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance seedClockDiscrete {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1500000

/-- Bounds the clock-conditional difference after the physical exact seeds
are also averaged. Its right side is the same one-copy physical phase
loss paid by the original phase bridge. No clock independence of the
actual mean is assumed. -/
theorem actual_seed_clock_mean_phase_price {n k : ℕ} (kn : k≤n) {C : Type*} [Fintype C] [DecidableEq C]
    (M : ExactSeeds n k → Model (Fin n) C) (order : ExactSeeds n k → List (C×Fin n))
    (cap K h : ℕ) (τ p α t w : ℝ) (mask : ExactSeeds n k → Bool) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (η : Measure (Fin n → ℝ)) [IsProbabilityMeasure η] :
    let σ := fixedSeedLaw kn
    let D (S : ExactSeeds n k) := randomEdges (M S).slow
    let I := PhysicalCell (Fin n) K (Fintype.card (Fin n))
    let P (S : ExactSeeds n k) := Measure.pi (fun _ : ↥(D S) ⊕ I => μ)
    let b (S : ExactSeeds n k) (x : Bits (↥(D S)⊕I)) := liftFree (D S) (fun i => x (.inl i))
    let A (S : ExactSeeds n k) (ω : Fin n → ℝ) := through (withDelay (withCaps (M S) cap K) ω) τ
    let st (S : ExactSeeds n k) : State (Fin n) C := initial (order S) (∅ : Finset C)
    let X (S : ExactSeeds n k) (x : Bits (↥(D S)⊕I)) (ω : Fin n → ℝ) := originalField (A S ω) (order S) (b S x) τ p α
    let sharp (S : ExactSeeds n k) (x : Bits (↥(D S)⊕I)) (ω : Fin n → ℝ) :=
      α*((ordinaryMass (fun i => (members (M S) i).card) (st S).seen K (wordColumns (M S)
        (physicalWord (A S ω) (b S x) K (Fintype.card (Fin n)) (st S) (fun i => x (.inr i)))) h:ℝ)-expectedMass (V:=Fin n) (C:=C) (M S) (st S).seen p h)
    let Φ (S : ExactSeeds n k) (x : Bits (↥(D S)⊕I)) (ω : Fin n → ℝ) := unitPhase t w (if mask S then X S x ω else 0)
    let Ψ (S : ExactSeeds n k) (x : Bits (↥(D S)⊕I)) (ω : Fin n → ℝ) := unitPhase t w (if mask S then sharp S x ω else 0)
    let Z S ω := ∫ x,Φ S x ω ∂P S
    let R S ω := ∫ x,Ψ S x ω ∂P S
    (∫ ω,‖(∫ S,Z S ω ∂σ)-(∫ S,R S ω ∂σ)‖^2 ∂η)≤
      ∫ S,∫ y,‖Φ S y.1 y.2-Ψ S y.1 y.2‖^2 ∂(P S).prod η ∂σ := by
  intro σ D I P b A st X sharp Φ Ψ Z R
  letI : IsProbabilityMeasure σ := by
    change IsProbabilityMeasure (fixedSeedLaw kn)
    unfold fixedSeedLaw
    infer_instance
  have obs (S) := physical_clock_mean_properties (M S) (order S) cap K h τ p α t w (mask S) μ
  exact seed_clock_phase_aggregation σ η Z R (fun S => (obs S).1) (fun S => (obs S).2.1)
    (fun S => (obs S).2.2.1) (fun S => (obs S).2.2.2) _
    (fun S => physical_clock_mean_phase_price (M S) (order S) cap K h τ p α t w (mask S) μ η)
end GTAll.Service
