import GTAll.PrescribedCompactTerminalPassage
namespace GTAll.Prescribed
open Real Topology Filter

/-- A fixed large integer horizon controls the two different limiting
Brownian tests simultaneously. No convergence of the bounded slope
between their respective slopes is assumed. -/
theorem terminal_bounds_from_compact_tests (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (lo hi : ℕ → ℝ)
    (p q C L : ℝ) (lower : Tendsto lo atTop (𝓝 p)) (upper : Tendsto hi atTop (𝓝 q))
    (finite : ∀ R : ℕ,0<R → ∀ δ>0,∀ᶠ n in atTop,lo R-δ≤g R n ∧ g R n≤hi R+δ)
    (gap : ∀ R : ℕ,L≤(R:ℝ) → ∀ δ>0,∀ᶠ n in atTop,|f n-g R n|≤C/R+δ)
    (ε : ℝ) (ep : 0<ε) : ∀ᶠ n in atTop,p-ε≤f n ∧ f n≤q+ε := by
  let δ := ε/4
  have dp : 0<δ := by dsimp [δ]; positivity
  have castGrow : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp castGrow).const_mul C
  simp only [mul_zero] at small
  have cheap : ∀ᶠ R : ℕ in atTop,C/(R:ℝ)<δ := by
    simpa only [div_eq_mul_inv] using small.eventually (gt_mem_nhds dp)
  obtain ⟨R,rl,rh,rp,large,price⟩ := ((lower.eventually (Metric.ball_mem_nhds _ dp)).and
    ((upper.eventually (Metric.ball_mem_nhds _ dp)).and ((eventually_gt_atTop (0:ℕ)).and
      ((castGrow.eventually_ge_atTop L).and cheap)))).exists
  change dist (lo R) p<δ at rl
  change dist (hi R) q<δ at rh
  rw [Real.dist_eq,abs_lt] at rl rh
  filter_upwards [finite R rp δ dp,gap R large δ dp] with n walls close
  obtain ⟨left,right⟩ := abs_le.mp close
  dsimp only [δ] at rl rh walls price left right
  constructor <;> linarith only [rl.1,rh.2,walls.1,walls.2,price,left,right]
end GTAll.Prescribed
