import GTAll.DeadlineSampleScales
import GTAll.DeadlineManuscriptMask

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical

/-- At every physical rank below the chosen upper rank, the two error
budgets needed by the discrete comparison follow from the individual
mask evaluated at the actual seed sample and the center at its true budget. -/
theorem original_seed_errors_until {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (order : List (C × V)) {c d q B C_A a₀ C₀ C_m kH F g : ℝ}
    (u : ℕ) (np : 0<(Fintype.card V:ℝ)) (dp : 1≤d) (Bp : 0<B) (cp : 1≤C_m) (gn : 0≤g)
    (mask : manuscriptDeadlineMask M order c d q B C_A a₀ C₀ C_m kH) :
    let n : ℝ := Fintype.card V
    let p := d/n
    let H := B*n/d^4
    let ℓ := Real.log n
    let A := H/ℓ^5
    let S₂ := ∑ i : C,((members M i).card:ℝ)^2
    let S₃ := ∑ i : C,((members M i).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => M.threshold v=2)).card:ℝ)
    let L := (M.slow.card:ℝ)/n
    let γ := S₂/n
    let ρ (h : ℕ) := retainedMass (1+p*S₂) (γ*kH) (p^2*S₃) h
    1/2≤L → 1≤ℓ → γ≤g → (u:ℝ)≤H →
    RetainedCenter L (M₂*p^2) (1+p*S₂) γ (p^2*S₃) H kH F →
    (M.seed.card:ℝ)≤3*H ∧ |((M.slow∩M.seed).card:ℝ)-kH*M.slow.card/n|≤2*A ∧
    (∀ h≤u,|(h:ℝ)+expectedMass M (initial order ∅).seen p h-ρ h|≤(1+g)*d*A) := by
  let n : ℝ := Fintype.card V
  let H := B*n/d^4
  let A := H/(Real.log n)^5
  let S₂ := ∑ i : C,((members M i).card:ℝ)^2
  let M₂ := ((univ.filter (fun v => M.threshold v=2)).card:ℝ)
  have dpos := zero_lt_one.trans_le dp
  have Hp : 0<H := by dsimp only [H,n]; positivity
  have sz := mask.2.2.2.2.2.2.2.2.1
  dsimp only
  intro half ll gg cap cen
  obtain ⟨budget,seedMax,profileMax,_⟩ := deadline_sample_scales (g:=g) cen
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) half Hp dp ll cp gn gg sz
  have raw := actual_mask_seed_bounds M order np mask
  have bound := (raw u cap).1
  refine ⟨budget,bound.trans (by convert seedMax using 1; ring),?_⟩
  intro h hu
  exact ((raw h ((by exact_mod_cast hu : (h:ℝ)≤u).trans cap)).2).trans (by simpa only [mul_div_assoc] using profileMax)

end GTAll.Service
