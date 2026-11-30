import GTAll.GraphDeadlineCoefficients
import GTAll.RetainedProjectedCenter

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical

/-- Every passing original seed mask puts the unprojected graph in the
precise rectangle used to construct the retained center. All counts are
sampled ones; the refined seed and susceptibility conditions are untouched. -/
theorem passing_mask_rectangle {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (M : Model V C) (order : List (C × V)) {c d q B C_A a C₀ C_m k : ℝ} (cp : 0<c) (dp : 0<d)
    (mask : manuscriptDeadlineMask M order c d q B C_A a C₀ C_m k) :
    let n : ℝ := Fintype.card V
    let M₁ := ((univ.filter (fun v => M.threshold v=1)).card:ℝ)
    let M₂ := ((univ.filter (fun v => M.threshold v=2)).card:ℝ)
    let S₂ := ∑ i : C,((members M i).card:ℝ)^2
    let S₃ := ∑ i : C,((members M i).card:ℝ)^3
    0≤1-M₁*(d/n) ∧ S₂∈Set.Icc (n/(2*c)) (2*n/c) ∧
      S₃∈Set.Icc (n*d^2/(2*c^3)) (2*n*d^2/c^3) ∧ M₂∈Set.Icc (n*q/2) (3*n*q/2) ∧
      (∀ i,((members M i).card:ℝ)≤C_A*d^2*Real.log n) ∧ |S₂/n-1/c|≤a/(Real.log n)^2 ∧
      |M₂/(n*q)-1|≤a/(Real.log n)^2 := by
  obtain ⟨count,sus,third,two,maximum,_,refined,ref₂,_,_,_⟩ := mask
  refine ⟨?_,sus,third,two,maximum,refined,ref₂⟩
  apply nonneg_of_mul_nonneg_right (a:=d) _ dp
  have low := (abs_le.mp count).1
  linarith only [low,cp]

end GTAll.Service
