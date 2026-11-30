import GTAll.QuenchedPrintedBridgeNumerics
namespace GTAll.Quenched

/-- All auxiliary cap, strip and mask constants can be selected before
the environment, degree sequence, thresholds, clocks or private seeds.
Only the original sufficiently large cutoff L is prescribed. -/
theorem choose_original_quenched_constants {c q L : ℝ} (cp : 0<c) (qp : 0<q)
    (large : 1+16*c/q<L/2) :
    ∃ B K₀ J a₀ : ℝ,0<B ∧ 8*c*(L+1)≤B ∧ 4<(B*q/2)*(1/(2*c))^2 ∧
      B<K₀ ∧ 3≤J ∧ 8*c≤q*(1/(2*c)/2)*(J-1)*B ∧
      0<a₀ ∧ a₀≤1/64 ∧ c*a₀≤1/64 := by
  let B := 8*c*(L+1)+32*c^2/q+1
  have lp : 0<L := by linarith only [large,show 0≤16*c/q by positivity]
  have bp : 0<B := by dsimp only [B]; positivity
  have bg : 32*c^2/q<B := by dsimp only [B]; linarith only [show 0<8*c*(L+1) by positivity]
  let h := q*(1/(2*c)/2)*B
  let J := 3+8*c/h
  let a₀ := min (1/64) (1/(64*c))
  have hp : 0<h := by dsimp only [h]; positivity
  have a₀p : 0<a₀ := lt_min (by norm_num) (by positivity)
  refine ⟨B,B+1,J,a₀,bp,?_,?_,lt_add_one _,?_,?_,a₀p,min_le_left _ _,?_⟩
  · dsimp only [B]; linarith only [show 0≤32*c^2/q by positivity]
  · have b := (div_lt_iff₀ qp).mp bg
    have cc : 0<c^2 := sq_pos_of_pos cp
    rw [show B*q/2*(1/(2*c))^2=B*q/(8*c^2) by ring]
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [b])
  · dsimp only [J]; linarith only [show 0≤8*c/h by positivity]
  · have source : (8*c/h)*h=8*c := div_mul_cancel₀ _ hp.ne'
    calc 8*c ≤ 2*h+8*c := by linarith only [hp]
         _ = (J-1)*h := by dsimp only [J]; linarith only [source,show (3+8*c/h-1)*h=2*h+(8*c/h)*h by ring]
         _ = _ := by dsimp only [h]; ring
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) cp.le).trans_eq (by field_simp; ring)
end GTAll.Quenched
