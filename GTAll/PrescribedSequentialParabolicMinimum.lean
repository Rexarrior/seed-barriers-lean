import GTAll.CubicBands
import GTAll.PrescribedWindowTimeInterval

namespace GTAll.Prescribed
open Filter Topology Set Real

/-- Pathwise minimum in the positive-parameter comparison for the sequential window.
The only tail input is a pathwise quadratic envelope from time two onward. -/
theorem parabolic_minimum_localizes (f : ℝ → ℝ) (cf : Continuous f)
    (tail : ∃ C : ℝ,∀ r,2≤r → |f r|≤C*r^2) :
    Tendsto (fun L : ℝ => ⨅ r : Ici (0:ℝ), f r+L*(r.val-1)^2/2) atTop (𝓝 (f 1)) := by
  obtain ⟨C,tail⟩ := tail
  have c0 : 0≤C := by
    have h := tail 2 le_rfl
    linarith [abs_nonneg (f 2)]
  obtain ⟨m,_,smallest⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤2)) cf.continuousOn
  let B := |f m|+|f 1|+1
  have bp : 0<B := by dsimp [B]; positivity
  have root : (1:ℝ)∈Ici (0:ℝ) := by norm_num
  let one : Ici (0:ℝ) := ⟨1,root⟩
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,dp,near⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x:=1)) (ε/2) (half_pos ep)
  filter_upwards [eventually_ge_atTop (8*C+2*(B/δ^2))] with L large
  let g (r : Ici (0:ℝ)) := f r+L*(r.val-1)^2/2
  have divp := div_pos bp (sq_pos_of_pos dp)
  have lp : 0≤L := by linarith
  have lower (r : Ici (0:ℝ)) : f 1-ε/2≤g r := by
    by_cases close : |r.val-1|<δ
    · have h := near (show dist r.val 1<δ from close)
      rw [Real.dist_eq,abs_lt] at h
      dsimp [g]
      exact (show f 1-ε/2≤f r by linarith only [h.1]).trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg lp (sq_nonneg _)) (by norm_num)))
    · have sep : δ≤|r.val-1| := le_of_not_gt close
      have square := pow_le_pow_left₀ dp.le sep 2
      rw [sq_abs] at square
      have paid : B≤B/δ^2*(r.val-1)^2 := by
        calc B = B/δ^2*δ^2 := (div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos dp))).symm
             _ ≤ _ := mul_le_mul_of_nonneg_left square divp.le
      have strength := mul_le_mul_of_nonneg_right large (sq_nonneg (r.val-1))
      by_cases end' : r.val≤2
      · have min' : f m≤f r := smallest ⟨r.property,end'⟩
        dsimp only [B] at paid
        dsimp only [g]
        nlinarith only [ep,paid,strength,min',neg_abs_le (f m),le_abs_self (f 1),
          mul_nonneg c0 (sq_nonneg (r.val-1))]
      · have r2 : 2≤r.val := le_of_lt (lt_of_not_ge end')
        have rbound : r.val^2≤4*(r.val-1)^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr r2) (show 0≤3*r.val-2 by linarith)]
        have cmul := mul_le_mul_of_nonneg_left rbound c0
        have fbound := (abs_le.mp (tail r r2)).1
        dsimp only [B] at paid
        dsimp only [g]
        nlinarith only [ep,paid,strength,cmul,fbound,le_abs_self (f 1),abs_nonneg (f m)]
  have nonempty : Nonempty (Ici (0:ℝ)) := ⟨one⟩
  letI := nonempty
  have below : BddBelow (range g) := ⟨f 1-ε/2,by rintro _ ⟨r,rfl⟩; exact lower r⟩
  have left := le_ciInf lower
  have right : (⨅ r,g r)≤f 1 := (ciInf_le below one).trans_eq (by simp [g,one])
  change dist (⨅ r,g r) (f 1)<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end GTAll.Prescribed
