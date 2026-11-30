import GTAll.PrescribedRows
import GTAll.Center
import GTAll.ERGridPeak

namespace GTAll.ERCenter

open GTAll.Rows GTAll.Prescribed Finset

/-- Numerator of the forward difference of the exact finite seed center. -/
noncomputable def slope (n p : ℝ) (g : ℕ → ℝ) (t : ℕ) :=
  1-bin p t g-(n-t)*(bin p (t+1) g-bin p t g)

noncomputable def height (n p : ℝ) (g : ℕ → ℝ) (t : ℕ) := gridValue n t (bin p t g)

theorem grid_difference (n p : ℝ) (g : ℕ → ℝ) (t : ℕ)
    (h : bin p t g<1) (h' : bin p (t+1) g<1) :
    height n p g (t+1)-height n p g t=
      slope n p g t/((1-bin p t g)*(1-bin p (t+1) g)) := by
  have e : bin p t g+(bin p (t+1) g-bin p t g)=bin p (t+1) g := by ring
  simpa only [height,slope,Nat.cast_succ,e] using
    grid_increment n t (bin p t g) (bin p (t+1) g-bin p t g) h.ne (by rw [e]; exact h'.ne)

theorem slope_step (n p : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    slope n p g (t+1)-slope n p g t= -(n-t-1)*p^2*bin p t (delta (delta g)) := by
  unfold slope; rw [Nat.cast_succ]
  have h := curvature p t g
  linear_combination (-(n-t-1))*h

theorem bin_lipschitz {p : ℝ} (hp : 0≤p) (hp' : p≤1) (g : ℕ → ℝ) (C : ℝ)
    (h : ∀ j,|delta g j|≤C) (t : ℕ) : |bin p t g-g 0|≤t*p*C := by
  induction t with
  | zero => simp [bin]
  | succ t ih =>
    have bd := bin_range hp hp' t (fun j => (abs_le.mp (h j)).1) (fun j => (abs_le.mp (h j)).2)
    have step : |bin p (t+1) g-bin p t g|≤p*C := by
      rw [increment,abs_mul,abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (abs_le.mpr bd) hp
    have iden : bin p (t+1) g-g 0=(bin p (t+1) g-bin p t g)+(bin p t g-g 0) := by ring
    rw [iden,Nat.cast_succ]; apply (abs_add_le _ _).trans
    linarith only [step,ih]

theorem grid_tangent {n p : ℝ} (hp : 0≤p) (hp' : p≤1) (g : ℕ → ℝ)
    (h : ∀ j,|g j|≤1) (t : ℕ) (hn : (t:ℝ)≤n) :
    let s := delta (delta g) 0
    |slope n p g t-(slope n p g 0-n*p^2*s*t)| ≤
      p^2*(t+1)*|s| *t+8*n*p^3*t^2 := by
  let s := delta (delta g) 0
  let E (j : ℕ) := slope n p g j-(slope n p g 0-n*p^2*s*j)
  have h3 (j : ℕ) : |delta (delta (delta g)) j| ≤ 8 := by
    convert GTAll.Prescribed.abs_delta h 3 j using 1; norm_num
  have step (j : ℕ) (hj : j<t) :
      |E (j+1)-E j|≤ p^2*(t+1)*|s|+8*n*p^3*t := by
    have jn : (j:ℝ)+1≤n := (show (j:ℝ)+1 ≤ t by exact_mod_cast Nat.succ_le_of_lt hj).trans hn
    have nn : 0≤n := (Nat.cast_nonneg t).trans hn
    let q := bin p j (delta (delta g))
    have b : |q-s|≤j*p*8 := bin_lipschitz hp hp' _ 8 h3 j
    have eq : E (j+1)-E j=p^2*((j+1)*s-(n-j-1)*(q-s)) := by
      dsimp only [E,q]; rw [Nat.cast_succ]
      linear_combination slope_step n p g j
    rw [eq,abs_mul,abs_of_nonneg (sq_nonneg p)]
    have a := abs_sub ((j+1:ℝ)*s) ((n-j-1)*(q-s))
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤j+1),
      abs_of_nonneg (by linarith : 0≤n-j-1)] at a
    have jt : (j:ℝ) ≤ t := by exact_mod_cast hj.le
    have j1 := mul_le_mul_of_nonneg_right (add_le_add_right jt 1) (abs_nonneg s)
    have j2 := mul_le_mul (by linarith : n-j-1≤n) b (abs_nonneg _) nn
    have j3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right jt hp) (by positivity : 0≤8*n)
    nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg p),mul_le_mul_of_nonneg_left j1 (sq_nonneg p),
      mul_le_mul_of_nonneg_left j2 (sq_nonneg p),mul_le_mul_of_nonneg_left j3 (sq_nonneg p)]
  have tel := Finset.sum_range_sub E t
  have e0 : E 0=0 := by simp [E]
  rw [e0,sub_zero] at tel
  have ab := Finset.abs_sum_le_sum_abs (fun j => E (j+1)-E j) (range t)
  have up := sum_le_sum (s:=range t) (fun j hj => step j (mem_range.mp hj))
  rw [tel] at ab
  simp only [sum_const,card_range,nsmul_eq_mul] at up
  change |E t|≤_
  nlinarith only [ab,up]

end GTAll.ERCenter
