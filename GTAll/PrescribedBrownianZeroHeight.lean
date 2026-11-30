import GTAll.PrescribedSparseBrownianCrossing
import GTAll.PrescribedLowParabolicHeights
namespace GTAll.Prescribed
open Filter Topology Set Real MeasureTheory ProbabilityTheory

/-- From the defining Gaussian marginals and independent disjoint
increments, the printed probability tends to zero at height zero
uniformly over slopes bounded below. The proof chooses its own times. -/
theorem original_parabolic_heights_to_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (standard : ∀ t : ℝ,0≤t → P.map (B t)=gaussianReal 0 t.toNNReal)
    (incLaw : ∀ s t : ℝ,0≤s → s≤t → P.map (fun ω => B t ω-B s ω)=gaussianReal 0 (t-s).toNNReal)
    (ind : ∀ t : ℕ → ℝ,(∀ k,0≤t k) → StrictAnti t → iIndepFun (fun k ω => B (t k) ω-B (t (k+1)) ω) P)
    (L : ℝ) (x ℓ : ℕ → ℝ) (height : Tendsto x atTop (𝓝 0)) (drift : ∀ᶠ n in atTop,L≤ℓ n) :
    Tendsto (fun n => parabolicSurvival P B (x n) (ℓ n)) atTop (𝓝 0) := by
  let u (k : ℕ) := (1/2:ℝ)^(2^k : ℕ)
  let t (k : ℕ) := (u k)^2
  let b (k : ℕ) := sqrt (1-(u k)^2)
  let s (k : ℕ) := u k*b k
  have up (k) : 0<u k := pow_pos (by norm_num) _
  have small (k) : u k≤1/2 := by
    simpa only [u,pow_one] using pow_le_pow_of_le_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num) (Nat.one_le_two_pow (n:=k))
  have tn (k) : 0<t k := sq_pos_of_pos (up k)
  have t1 (k) : t k<1 := by
    have h := pow_le_pow_left₀ (up k).le (small k) 2
    dsimp only [t]
    linarith only [h]
  have bp (k) : 0<b k := sqrt_pos.mpr (sub_pos.mpr (t1 k))
  have sp (k) : 0<s k := mul_pos (up k) (bp k)
  have next (k : ℕ) : t (k+1)=(t k)^2 := by
    dsimp only [t,u]
    rw [Nat.pow_succ, pow_mul]
  have decr : StrictAnti t := strictAnti_nat_of_succ_lt (fun k => by
    rw [next]
    nlinarith only [mul_pos (tn k) (sub_pos.mpr (t1 k))])
  have step (k) : (s k)^2=t k-t (k+1) := by
    dsimp only [s,b]
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr (t1 k).le),next]
    dsimp only [t]
    ring
  have ug : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    exact .of_forall (fun n => (Nat.lt_two_pow_self (n:=n)).le)
  have uz : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).comp ug
  have bz : Tendsto b atTop (𝓝 1) := by
    simpa only [b,zero_pow (by decide : 2≠0),sub_zero,sqrt_one] using
      ((tendsto_const_nhds (x:=1)).sub (uz.pow 2)).sqrt
  have ratio : Tendsto (fun k => t k/s k) atTop (𝓝 0) := by
    have z := uz.div bz one_ne_zero
    rw [zero_div] at z
    exact z.congr (fun k => by dsimp only [s,t]; field_simp [(up k).ne',(bp k).ne']; ring)
  have coeff : Tendsto (fun k => -L+t k/2) atTop (𝓝 (-L)) := by
    simpa only [t,zero_pow (by decide : 2≠0),zero_div,add_zero] using
      (tendsto_const_nhds (x:=(-L))).add ((uz.pow 2).div_const 2)
  have room := ratio.mul coeff
  rw [zero_mul] at room
  have neg := gaussian_sparse_drift_crossing P B bm t s t sp tn step (fun k => (next k).symm)
    (fun k => standard _ (tn _).le)
    (fun k => incLaw _ _ (tn _).le (decr (Nat.lt_succ_self k)).le)
    (ind t (fun k => (tn k).le) decr) ratio L (room.congr (fun k => by ring))
  exact parabolic_low_heights_from_crossing P B bm t (fun k => (tn k).le) L neg x ℓ height drift
end GTAll.Prescribed
