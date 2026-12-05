import GTAll.PrescribedWindowLocalizedMinimum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GTAll.Prescribed
open Set Real Filter Topology

/-- Pathwise global localization used in the large positive lam part of the
sequential approximation. The entire half-line is included. The two path
hypotheses are continuous sample paths and a quadratic envelope past time 2. -/
theorem sequential_global_path_minimum (f : ℝ → ℝ) (cont : Continuous f)
    (tail : ∃ C : ℝ,∀ r≥2,|f r|≤C*r^2) :
    Tendsto (fun lam : ℝ => sInf ((fun r => f r+lam^(3/2:ℝ)*(r-1)^2/2) '' Ici 0)) atTop (𝓝 (f 1)) := by
  obtain ⟨C,envelope⟩ := tail
  obtain ⟨u,_,minimum⟩ := isCompact_Icc.exists_isMinOn (show (Icc (0:ℝ) 2).Nonempty from ⟨0,by norm_num⟩) cont.continuousOn
  let M := max |f u| |C|
  have mn : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
  have compact {r : ℝ} (hr : r∈Icc 0 2) : -M≤f r :=
    (neg_le_neg (le_max_left |f u| |C|)).trans ((neg_abs_le _).trans (minimum hr))
  have after {r : ℝ} (hr : 2≤r) : -M*r^2≤f r := by
    have bound := (envelope r hr).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_right |f u| |C|)) (sq_nonneg r))
    linarith only [(abs_le.mp bound).1]
  have H : Tendsto (fun lam : ℝ => lam^(3/2:ℝ)/2) atTop atTop := by
    simpa only [div_eq_mul_inv,mul_comm (_:ℝ) (2:ℝ)⁻¹] using (tendsto_const_mul_atTop_of_pos (by norm_num : 0<(2:ℝ)⁻¹)).mpr (tendsto_rpow_atTop (by norm_num : 0<(3/2:ℝ)))
  apply Metric.tendsto_nhds.mpr
  intro e ep
  obtain ⟨δ,dp,close⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=1)) (e/2) (half_pos ep)
  let K := 4*M+|f 1|+1
  have kp : 0<K := by dsimp [K]; positivity
  filter_upwards [H.eventually_ge_atTop K,H.eventually_ge_atTop (K/δ^2)] with lam big gain
  let h := lam^(3/2:ℝ)/2
  let Y r := f r+lam^(3/2:ℝ)*(r-1)^2/2
  have hn : 0≤h := kp.le.trans big
  have pay : K≤h*δ^2 := (div_le_iff₀ (sq_pos_of_pos dp)).mp gain
  have bound {r : ℝ} (rn : 0≤r) : f 1-e/2≤Y r := by
    change f 1-e/2≤f r+lam^(3/2:ℝ)*(r-1)^2/2
    by_cases near : |r-1|<δ
    · have localE := close (show dist r 1<δ by simpa only [Real.dist_eq] using near)
      rw [Real.dist_eq,abs_lt] at localE
      linarith only [localE.1,mul_nonneg hn (sq_nonneg (r-1)),show h*(r-1)^2=lam^(3/2:ℝ)*(r-1)^2/2 by dsimp [h]; ring]
    by_cases r2 : r≤2
    · have sq := pow_le_pow_left₀ dp.le (le_of_not_gt near) 2
      rw [sq_abs] at sq
      have priced := pay.trans (mul_le_mul_of_nonneg_left sq hn)
      have low := compact ⟨rn,r2⟩
      dsimp only [K,h] at priced
      linarith only [low,priced,le_abs_self (f 1),mn,ep]
    · have two : 2≤r := (lt_of_not_ge r2).le
      have large : 1≤(r-1)^2 := one_le_pow₀ (by linarith only [two] : 1≤r-1)
      have sq : r^2≤4*(r-1)^2 := by nlinarith only [mul_nonneg (by linarith only [two] : 0≤r-2) (by linarith only [two] : 0≤3*r-2)]
      have cover := mul_le_mul_of_nonneg_left sq mn
      have rem := mul_le_mul_of_nonneg_left large (show 0≤|f 1|+1 by positivity)
      have paid := mul_le_mul_of_nonneg_right big (sq_nonneg (r-1))
      dsimp only [K] at paid
      linarith only [after two,cover,rem,paid,le_abs_self (f 1),ep]
  let S := Y '' Ici 0
  have inside : f 1∈S := ⟨(1:ℝ),show (0:ℝ)≤1 by norm_num,by simp [Y]⟩
  have lb : f 1-e/2∈lowerBounds S := by rintro _ ⟨r,hr,rfl⟩; exact bound hr
  have lo := le_csInf (show S.Nonempty from ⟨_,inside⟩) lb
  have hi := csInf_le (show BddBelow S from ⟨_,lb⟩) inside
  change dist (sInf S) (f 1)<e
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [lo,hi,ep]

end GTAll.Prescribed
