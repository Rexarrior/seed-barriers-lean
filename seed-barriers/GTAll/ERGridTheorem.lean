import GTAll.ERGridGeometry

namespace GTAll.ERCenter

open Filter Set GTAll.Rows

theorem grid_location {c q L d n : ℝ} {g : ℕ → ℝ} (law : ThresholdLaw c q d g)
    (geom : GridGeometry c q L d n g) (hc : 0<c) (hq : 0<q) :
    let M := cutoff L n d
    let B := height n (d/n) g
    ∃ k,0<k ∧ k<M ∧ 0<B k ∧
      (slope n (d/n) g k=0 → k+1<M) ∧
      (∀ j,Maximizes B M j ↔ j=k ∨ (slope n (d/n) g k=0 ∧ j=k+1)) ∧
      ∀ j,Maximizes B M j →
        |(j:ℝ)/n-c/(s g*d^3)| ≤ (24*L^2/q)/d^5+2/n := by
  let M := cutoff L n d
  let p := d/n
  let B := height n p g
  let J := slope n p g
  let K := s g*d^2
  have nn := geom.pop
  have dp : 0<d := by linarith [geom.dn]
  have sp := (half_pos hq).trans_le geom.curv
  have kp : 0<K := mul_pos sp (sq_pos_of_pos dp)
  have p0 := div_nonneg dp.le nn.le
  have less (j : ℕ) := no_marks p p0 geom.rate j g law.zero (fun k => (law.support k).2)
  have step (j : ℕ) := grid_difference n p g j (less j) (less (j+1))
  have den (j : ℕ) := mul_pos (sub_pos.mpr (less j)) (sub_pos.mpr (less (j+1)))
  have pos (j : ℕ) : 0<J j ↔ B j<B (j+1) := by
    conv_rhs => rw [← sub_pos]
    rw [show B (j+1)-B j=_ from step j,div_pos_iff_of_pos_right (den j)]
  have neg (j : ℕ) : J j<0 ↔ B (j+1)<B j := by
    conv_rhs => rw [← sub_neg]
    rw [show B (j+1)-B j=_ from step j,div_lt_iff₀ (den j),zero_mul]
  obtain ⟨k,kz,km,bpos,jprev,jk,tie,rule⟩ := grid_peak B J M geom.size
    (by change 0<slope n (d/n) g 0; rw [slope_at_zero law dp nn]; exact div_pos hc dp)
    geom.negative geom.decreasing (fun j _ => pos j) (fun j _ => neg j)
  have bz : B 0=0 := by simp [B,height,gridValue,bin,law.zero]
  refine ⟨k,kz,km,bz ▸ bpos,tie,rule,?_⟩
  intro j hmax
  have con := (rule j).mp hmax
  have span : k≤j ∧ j≤k+1 := by rcases con with rfl|⟨_,rfl⟩ <;> omega
  let err := 12*L^2/d^3
  let z := c/(s g*d^3)
  have cz : K*z=c/d := by dsimp [K,z]; field_simp; ring
  have e0 := (abs_le.mp (geom.approximation k km.le)).1
  have e1 := (abs_le.mp (geom.approximation (k-1) (by omega))).2
  have ce : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  rw [ce] at e1
  change -err≤J k-(c/d-K*(k/n)) at e0
  change J (k-1)-(c/d-K*((k-1)/n))≤err at e1
  rw [← cz] at e0 e1
  have a : z-(k:ℝ)/n≤err/K := by apply (le_div_iff₀ kp).mpr; linarith only [e0,jk]
  have b : ((k:ℝ)-1)/n-z≤err/K := by apply (le_div_iff₀ kp).mpr; linarith only [e1,jprev]
  have er : err/K≤(24*L^2/q)/d^5 := by
    have small := mul_le_mul_of_nonneg_right geom.curv (sq_nonneg d)
    have ep : 0≤err := by dsimp [err]; positivity
    have bd := div_le_div_of_nonneg_left ep (mul_pos (half_pos hq) (sq_pos_of_pos dp)) small
    convert bd using 1
    dsimp [err]; field_simp; ring
  have ja : (k:ℝ)/n≤j/n := div_le_div_of_nonneg_right (by exact_mod_cast span.1) nn.le
  have jb : (j:ℝ)/n≤(k+1)/n := div_le_div_of_nonneg_right (by exact_mod_cast span.2) nn.le
  have e : ((k:ℝ)+1)/n=((k:ℝ)-1)/n+2/n := by ring
  rw [e] at jb
  apply abs_le.mpr
  constructor <;> change _ ≤ _ <;> dsimp only [z] at a b <;>
    linarith only [a,b,ja,jb,er,div_nonneg (by norm_num : (0:ℝ)≤2) nn.le]

/-- The full grid location and multiplicity clauses of the ER-center theorem.
    When d^5/n tends to zero and d tends to infinity, d^5 ≤ n holds eventually.
    The coefficients in the error bound are uniform over all admissible threshold laws. -/
theorem er_grid (c q L : ℝ) (hc : 0<c) (hq : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop, ∀ n : ℝ, d^5≤n → ∀ g : ℕ → ℝ,ThresholdLaw c q d g →
    let M := cutoff L n d
    let B := height n (d/n) g
    ∃ k,0<k ∧ k<M ∧ 0<B k ∧
      (slope n (d/n) g k=0 → k+1<M) ∧
      (∀ j,Maximizes B M j ↔ j=k ∨ (slope n (d/n) g k=0 ∧ j=k+1)) ∧
      ∀ j,Maximizes B M j →
        |(j:ℝ)/n-c/(s g*d^3)| ≤ (24*L^2/q)/d^5+2/n := by
  filter_upwards [grid_geometry c q L hc hq large] with d geom
  exact fun n hn g law => grid_location law (geom n hn g law) hc hq

end GTAll.ERCenter
