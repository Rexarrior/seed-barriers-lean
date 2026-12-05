import GTAll.AnnealedPhysicalMinimum
import GTAll.AnnealedVanishingLocalizationCosts

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Marks GTAll.Rows GTAll.HitTimes GTAll.Quenched
open Classical

/-- The minimum on the full early integer interval of the actual completed
mark queue equals x w_q plus its centered count at the first maximizing
rank, up to an error o_P(w_q). The bound is uniform in the seed labels. -/
theorem original_early_minimum_limit {d : ℕ → ℝ} (c q₀ L x : ℝ) (cp : 0<c) (qp : 0<q₀)
    (large : 1+16*c/q₀<L) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) (S : ∀ n,Finset (Fin n)) :
    let q n := (ν n).real {2}
    let g n := thresholdCDF (ν n)
    let M (n : ℕ) := cutoff L n (d n)
    let k (n : ℕ) := firstGridMax (height n (d n/n) (g n)) (M n)
    let C (n : ℕ) := height n (d n/n) (g n) (k n)
    let w (n : ℕ) := sqrt (n/(q n*d n^3))
    (∀ᶠ n in atTop,(S n).card=⌊C n+x*w n⌋₊) → ∀ ε : ℝ,0<ε →
    Tendsto (fun n =>
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
      let F (t : ℕ) (z : (Fin n → ℕ) × Innovations n (Fin n)) :=
        ((S n).card:ℝ)+lastingCount (S n) z.1 (fullTape (S n) z.1 z.2) t-t
      P.real {z | ¬∃ j≤M n,(∀ t≤M n,F j z≤F t z) ∧
        |F j z-(x*w n+centeredCount (S n) (ν n) (μ n) (k n) z)|≤ε*w n}) atTop (𝓝 0) := by
  intro q g M k C w card ε ep
  let K := 1+4*L
  have Lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  have Kp : 0≤K := by dsimp [K]; positivity
  have growth := (component_window_rates pos lower upper).1
  have price := explicit_localization_cost_limit growth (16*64^2*K*L/q₀^2) (512*K/ε^2)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ price
  filter_upwards [window_seventh_power pos upper,growth.eventually (original_early_minimum_price c q₀ L x cp qp large),
    growth.eventually (actual_shift_absorption L x ε ep),growth.eventually_ge_atTop 2,atoms,edge,card]
    with n n7 finite absorb d2 ha rate sc
  let a := sqrt (sqrt (d n))
  let R := (n:ℝ)/(d n^3*a)
  let E := ε*w n/2
  let G := q₀*d n^2/(64*n)*R^2
  let D := 1+|x*w n| *(2*L/d n^2)
  have dp : 0<d n := by linarith only [d2]
  have np := (pow_pos dp 7).trans_le n7
  have qpos := qp.trans_le ha.2.2
  have wpos : 0<w n := sqrt_pos.mpr (div_pos np (mul_pos qpos (pow_pos dp _)))
  have scale := localization_scale_price d2 n7 qpos measureReal_le_one qp Lp.le Kp ep
  have r2 : 2≤R := scale.1
  have epos : 0<E := half_pos (mul_pos ep wpos)
  have sum : D+E≤ε*w n := by
    have z := absorb (w n) scale.2.1
    change D≤ε*w n/2 at z
    dsimp only [E]; linarith only [z]
  have bound := finite n n7 (ν n) (μ n) ha.1 ha.2.1 ha.2.2 rate (S n) sc R E r2 epos
  dsimp only at bound
  apply (measureReal_mono ?_).trans (bound.trans ?_)
  · intro z hz certificate
    obtain ⟨j,jh,best,diff⟩ := certificate
    exact hz ⟨j,jh,best,diff.trans sum⟩
  · have cap : (M n:ℝ)≤L*n/d n^3 := Nat.floor_le (div_nonneg (mul_nonneg Lp.le np.le) (pow_nonneg dp.le _))
    have early := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cap (mul_nonneg (by norm_num : (0:ℝ)≤16) Kp)) (sq_nonneg G)
    apply (add_le_add_right early _).trans
    exact scale.2.2.trans_eq (by ring)

end GTAll.ERCenter
