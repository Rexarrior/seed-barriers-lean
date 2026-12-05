import GTAll.DeadlineWordTails
import GTAll.DeadlineStationaryCurve
import GTAll.ConditionalProfile
import GTAll.SeededFieldIndex

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Clocks
open Classical
variable {n : ℕ}

local instance (priority := 2000) maskVertexEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- For the actual fixed seed set and the original time-zero service order,
the expected mass in the short rectangle equals the profile used by the mask. -/
theorem graph_seed_expected_mass (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (p : ℝ) (h : ℕ) :
    let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    expectedMass M (initial order ∅).seen p h=componentMean (members M) p S h := by
  let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S (labelOrder ord)
  unfold expectedMass componentMean
  apply sum_congr rfl
  intro c _
  have hit : c∈(initial order ∅).seen ↔ S∈seedHit (members M c) := by
    rw [initially_seen_iff_seed]
    change (∃ v∈S,ordinaryComponent r H v=some c) ↔ _
    simp [seedHit,members,M,graphModel,Finset.Nonempty,Set.mem_setOf_eq,Finset.disjoint_left]
  dsimp only [order,M] at hit
  simp only [hit]

/-- Both seed-count errors and the profile error transfer from the exact
seed budget to the stationary budget. The retained mass has linear k dependence. -/
theorem deadline_mask_budget_shift {p L n S₂ S₃ k kH h f kOut t v E : ℝ}
    (np : 0<n) (L₀ : 0≤L) (Ln : L≤n) (s₂ : 0≤S₂) (seeds : |k-kH|≤t)
    (outside : |kOut-k*L/n|≤v)
    (profile : |h+f-retainedMass (1+p*S₂) ((S₂/n)*k) (p^2*S₃) h|≤E) :
    |kOut-kH*L/n|≤v+t ∧
    |h+f-retainedMass (1+p*S₂) ((S₂/n)*kH) (p^2*S₃) h|≤E+(S₂/n)*t := by
  have fr : 0≤L/n := div_nonneg L₀ np.le
  have f1 : L/n≤1 := (div_le_one np).mpr Ln
  have se : |k*L/n-kH*L/n|≤t := by
    rw [show k*L/n-kH*L/n=(k-kH)*(L/n) by ring,abs_mul,abs_of_nonneg fr]
    exact (mul_le_mul_of_nonneg_right seeds fr).trans (mul_le_of_le_one_right ((abs_nonneg _).trans seeds) f1)
  have bias : |retainedMass (1+p*S₂) ((S₂/n)*k) (p^2*S₃) h-retainedMass (1+p*S₂) ((S₂/n)*kH) (p^2*S₃) h|≤(S₂/n)*t := by
    rw [show retainedMass (1+p*S₂) ((S₂/n)*k) (p^2*S₃) h-retainedMass (1+p*S₂) ((S₂/n)*kH) (p^2*S₃) h=(S₂/n)*(k-kH) by unfold retainedMass; ring,
      abs_mul,abs_of_nonneg (div_nonneg s₂ np.le)]
    exact mul_le_mul_of_nonneg_left seeds (div_nonneg s₂ np.le)
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add outside se),(abs_sub_le _ _ _).trans (add_le_add profile bias)⟩

end GTAll.Service
