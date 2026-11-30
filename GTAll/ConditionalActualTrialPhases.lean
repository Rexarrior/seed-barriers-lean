import GTAll.OriginalPhaseEnergy

namespace GTAll.Service
open Finset MeasureTheory GTAll.Energy GTAll.Revealment
open Classical

local instance : MeasurableSpace (ExactSeeds n a) := ⊤
local instance : DiscreteMeasurableSpace (ExactSeeds n a) := ⟨fun _ => trivial⟩
local instance (priority := 2000) trialPhaseVertexEq : DecidableEq (Vertex n) :=
  (inferInstance : LinearOrder (Vertex n)).toDecidableEq

/-- Exact joint characteristic function of the two masked physical phases at
given labels, induced graph, original free edge bits and numerical durations.
Only the two private exact-size seed sets are sampled independently. -/
theorem original_two_trial_phases {n a : ℕ} (ha : a≤n) (r : Vertex n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (timeZero scan : Equiv.Perm (Vertex n)) (walk : H.ConnectedComponent → Vertex n → Equiv.Perm (Vertex n))
    (cap K : ℕ) (τ p α w t₁ t₂ : ℝ) (duration : Vertex n → ℝ) (mask : ExactSeeds n a → Bool) :
    let M (s : Finset (Vertex n)) := graphModel r H s duration (labelOrder scan) (graphWalk r H walk) cap K (some τ)
    let order (s : ExactSeeds n a) := graphInitial r H s.val (labelOrder timeZero)
    let I := randomEdges (M ∅).slow
    ∀ b : Bits {e // e∈I},
    let X (s : ExactSeeds n a) := if mask s then originalField (M s.val) (order s) (liftFree I b) τ p α else 0
    let Z t := ∫ s,unitPhase t w (X s) ∂fixedSeedLaw ha
    (∫ ss : ExactSeeds n a × ExactSeeds n a,
       Complex.exp ((((t₁*X ss.1/w+t₂*X ss.2/w):ℝ):ℂ)*Complex.I)
       ∂(fixedSeedLaw ha).prod (fixedSeedLaw ha)) = Z t₁ * Z t₂ := by
  intro M order I b X Z
  have point (ss : ExactSeeds n a × ExactSeeds n a) :
      Complex.exp ((((t₁*X ss.1/w+t₂*X ss.2/w):ℝ):ℂ)*Complex.I)
        = unitPhase t₁ w (X ss.1)*unitPhase t₂ w (X ss.2) := by
    unfold unitPhase
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  simp_rw [point]
  letI : IsProbabilityMeasure (fixedSeedLaw ha) := by unfold fixedSeedLaw; infer_instance
  exact integral_prod_mul (μ:=fixedSeedLaw ha) (ν:=fixedSeedLaw ha) (fun s => unitPhase t₁ w (X s)) (fun s => unitPhase t₂ w (X s))

end GTAll.Service
