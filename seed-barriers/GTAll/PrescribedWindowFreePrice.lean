import GTAll.PrescribedWindowFreeTail

namespace GTAll.ClockMargins
open MeasureTheory Set GTAll.Pairing GTAll.Clocks

/-- A common exponential tail after normalization by √(Mr)+1.  This is uniform
down to zero time and uses the original stopped free-end maximum. -/
theorem free_end_normalized_tail {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {r U t : ℝ} (rn : 0≤r) (ru : r≤U) (ht : 1≤t) :
    let m := (endCount k:ℝ)*r
    let h := (16*Real.exp (4*U))*(Real.sqrt m+1)
    (inputLaw deg ν a ha).real {z | 1+t*h<freeEndMaximum deg idx r z} ≤ 2*Real.exp (-t) := by
  intro m h
  have mn : 0≤m := by dsimp [m]; positivity
  let A := Real.exp (4*U)
  let s := Real.sqrt m+1
  have A1 : 1≤A := Real.one_le_exp_iff.mpr (by linarith)
  have sp : 1≤s := by dsimp [s]; linarith only [Real.sqrt_nonneg m]
  have hp : 0<h := by change 0<16*A*s; positivity
  have tp : 0<t := zero_lt_one.trans_le ht
  have pr := free_end_maximum_tail deg idx ν a ha rn (mul_pos tp hp)
  apply pr.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have first : Real.exp (4*r)≤A := Real.exp_le_exp.mpr (by linarith)
  have second : Real.exp (2*r)≤A := Real.exp_le_exp.mpr (by linarith)
  have mg : m≤s^2 := by dsimp [s]; nlinarith [Real.sq_sqrt mn,Real.sqrt_nonneg m]
  have ah : 8*A*m≤h^2/2 := by
    have am := mul_le_mul_of_nonneg_left mg (by positivity : 0≤8*A)
    have Apos : 0≤A := by positivity
    have A2 := mul_le_mul_of_nonneg_left A1 Apos
    have scaled := mul_le_mul_of_nonneg_right A2 (sq_nonneg s)
    change 8*A*m≤(16*A*s)^2/2
    calc 8*A*m ≤ 8*A*s^2 := am
         _ = 8*(A*1*s^2) := by ring
         _ ≤ 8*(A*A*s^2) := mul_le_mul_of_nonneg_left scaled (by norm_num)
         _ ≤ 128*(A*A*s^2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
         _ = _ := by ring
  have bh : 4*A/3≤h/2 := by
    have h' := mul_le_mul_of_nonneg_left sp (by positivity : 0≤A)
    change 4*A/3≤16*A*s/2
    calc 4*A/3 ≤ 8*A := by linarith only [A1]
         _ = 8*(A*1) := by ring
         _ ≤ 8*(A*s) := mul_le_mul_of_nonneg_left h' (by norm_num)
         _ = _ := by ring
  have ab := mul_le_mul_of_nonneg_right first mn
  have bb := mul_le_mul_of_nonneg_right second (mul_pos tp hp).le
  have hi := mul_le_mul_of_nonneg_right bh (mul_pos tp hp).le
  have tsq := mul_le_mul_of_nonneg_right ht (sq_nonneg h)
  have denom : 0<2*(4*Real.exp (4*r)*(endCount k:ℝ)*r+2*Real.exp (2*r)*(t*h)/3) := by positivity
  rw [neg_div,neg_le_neg_iff]
  apply (le_div_iff₀ denom).mpr
  have budget : 2*(4*Real.exp (4*r)*(endCount k:ℝ)*r+2*Real.exp (2*r)*(t*h)/3)≤t*h^2 := by
    dsimp only [m] at ab ah
    nlinarith only [ab,ah,bb,hi,tsq]
  exact (mul_le_mul_of_nonneg_left budget tp.le).trans_eq (by ring)

end GTAll.ClockMargins
