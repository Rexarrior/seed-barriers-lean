import GTAll.QuenchedMaskCoefficientTests
namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Clocks GTAll.Marks
open Classical
local instance (priority := 2000) passingEnvGoodFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1250000
attribute [local irreducible] members selectedCenter projectedCoefficients graphInitial graphWalk ordinaryPower ordinaryRootSize ordinaryBlock manuscriptDeadlineMask graphModel

/-- A passing exact seed enforces the original reference gate pointwise:
the projected and empirical coefficients agree and every ordinary root
satisfies the same logarithmic component cutoff. -/
theorem original_mask_implies_reference_environment {n k : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph (Ordinary r)) [inst : DecidableEq H.ConnectedComponent]
    (x : Address n (Fin n) → Bool) (observed : (graph x).induce {i | r i=1}=H)
    (dp : 0<(d:ℝ)) (np : 0<(n:ℝ)) (c q A B a₀ C₀ C_m kH : ℝ)
    (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n)) :
    let e : EnvironmentPoint := ⟨n,(r,x)⟩
    let D := 4*(A+1)/(c/2)^2
    ∀ (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    manuscriptDeadlineMask M order c d q B D a₀ C₀ C_m kH → referenceGoodEvent c A d q e := by
  intro e D walk M order mask
  have tests := @graph_mask_observable_tests n k r H inst S ord scan walk c d q B D a₀ C₀ C_m kH mask
  refine ⟨coefficient_projection_fixed dp e np ?_,?_⟩
  · unfold inCoefficientBand empiricalCoefficients empiricalAtom empiricalPower
    dsimp only [e]
    rw [observed]
    exact ⟨tests.1,tests.2.1,tests.2.2.1,tests.2.2.2.1⟩
  · intro v
    change (ordinaryRootSize ((graph x).induce {i | r i=1}) v:ℝ)≤_
    rw [observed]
    exact tests.2.2.2.2 v
end GTAll.Service
