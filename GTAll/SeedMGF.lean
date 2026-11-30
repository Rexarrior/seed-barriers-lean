import GTAll.SeedIncrement

namespace GTAll.SeedDraw

open Finset

/-- Hoeffding bound for a centered finite uniform draw supported on [-D,D]. -/
theorem draw_mgf {I : Type*} (S : Finset I) (X : I → ℝ) (t : ℝ) {D : ℝ} (hD : 0<D)
    (hn : S.Nonempty) (center : ∑ i∈S,X i=0) (bound : ∀ i∈S,|X i|≤D) :
    avg S (fun i => Real.exp (t*X i))≤Real.exp ((t*D)^2/2) := by
  let a := (Real.exp (t*D)+Real.exp (-(t*D)))/2
  let b := (Real.exp (t*D)-Real.exp (-(t*D)))/(2*D)
  have point (i : I) (hi : i∈S) : Real.exp (t*X i)≤a+b*X i := by
    let p := (D+X i)/(2*D)
    let q := (D-X i)/(2*D)
    have low := (abs_le.mp (bound i hi)).1
    have high := (abs_le.mp (bound i hi)).2
    have p0 : 0≤p := div_nonneg (by linarith) (by positivity)
    have q0 : 0≤q := div_nonneg (by linarith) (by positivity)
    have pq : p+q=1 := by dsimp [p,q]; field_simp; ring
    have id : p*(t*D)+q* (-(t*D))=t*X i := by dsimp [p,q]; field_simp; ring
    have cv := convexOn_exp.2 (Set.mem_univ (t*D)) (Set.mem_univ (-(t*D))) p0 q0 pq
    simp only [smul_eq_mul,id] at cv
    apply cv.trans_eq
    dsimp [a,b,p,q]; field_simp; ring
  have size : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hn
  have av : avg S (fun i => Real.exp (t*X i))≤a := by
    apply (div_le_iff₀ size).mpr
    apply (sum_le_sum point).trans_eq
    rw [sum_add_distrib,←mul_sum,center,sum_const,nsmul_eq_mul]; ring
  exact av.trans (by simpa [a,Real.cosh_eq] using Real.cosh_le_exp_half_sq (t*D))

end GTAll.SeedDraw
