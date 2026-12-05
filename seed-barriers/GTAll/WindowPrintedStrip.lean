import GTAll.AnnealedMarkStripBudget
import GTAll.AnnealedLocalizationEvent
import GTAll.AnnealedGlobalPrice
import GTAll.AnnealedMinimumLimit

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Real GTAll.Marks GTAll.HitTimes GTAll.Quenched

/-- All nonnegative integer ranks at real distance at most u from the
center are included. The mark derivative estimate uses the enlarged
range 2L, so points past the early endpoint are still charged. -/
theorem original_unclipped_strip_price (c q L : ℝ) (cp : 0<c) (qp : 0<q) (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} → μ.real {true}=d/n →
    ∀ (S : Finset (Fin n)) (k : ℕ),k≤cutoff L n d → ∀ R e : ℝ,0≤R → R≤L*n/d^3 → 0<e →
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {z | ∃ t : ℕ, |(t:ℝ)-k|≤R ∧ e< |centeredCount S ν μ t z-centeredCount S ν μ k z|}≤
      128*(1+8*L)*R/e^2 := by
  have lp : 0<L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  filter_upwards [actual_early_strip_price c q (2*L) cp qp (by linarith),eventually_gt_atTop (0:ℝ)] with d bound dp
  intro n n5 ν μ _ _ ha hb hc rate S k hk R e rp cap ep P
  have np : 0≤(n:ℝ) := Nat.cast_nonneg _
  have kc : (k:ℝ)≤L*n/d^3 := (Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg (mul_nonneg lp.le np) (pow_nonneg dp.le 3)))
  let u := k-⌊R⌋₊
  let right := k+⌊R⌋₊
  let v := right-u
  have lo : u≤k := Nat.sub_le _ _
  have hi : k≤right := Nat.le_add_right _ _
  have endpoint : u+v=right := Nat.add_sub_of_le (lo.trans hi)
  have zone : right≤cutoff (2*L) n d := by
    apply Nat.le_floor
    dsimp only [right]; rw [Nat.cast_add]
    exact (add_le_add kc ((Nat.floor_le rp).trans cap)).trans_eq (by ring)
  have width : (v:ℝ)≤2*R := by
    have w : v≤2*⌊R⌋₊ := by dsimp [v,right,u]; omega
    exact (show (v:ℝ)≤2*(⌊R⌋₊:ℝ) by exact_mod_cast w).trans (mul_le_mul_of_nonneg_left (Nat.floor_le rp) (by norm_num))
  have bd := bound n n5 ν μ ha hb hc rate S u v k lo (endpoint ▸ hi) (endpoint ▸ zone) e ep
  apply (measureReal_mono ?_).trans (bd.trans ?_)
  · rintro z ⟨t,close,bad⟩
    obtain ⟨left,right'⟩ := abs_le.mp close
    have rightNat : t≤k+⌊R⌋₊ := by
      by_cases tk : t≤k
      · omega
      · have gap : ((t-k:ℕ):ℝ)≤R := by rw [Nat.cast_sub (le_of_not_ge tk)]; linarith
        have := Nat.le_floor gap; omega
    have leftNat : u≤t := by
      by_cases kt : k≤t
      · exact lo.trans kt
      · have gap : ((k-t:ℕ):ℝ)≤R := by rw [Nat.cast_sub (le_of_not_ge kt)]; linarith
        have p := Nat.le_floor gap; dsimp only [u]; omega
    exact ⟨t,leftNat,endpoint ▸ rightNat,bad⟩
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left width (by positivity : 0≤64*(1+4*(2*L)))).trans_eq (by ring)

/-- At exactly the printed radius the probability of an oscillation
larger than εw_q tends to zero. No logarithmic factor is lost to a
union over ranks because the maximum is controlled directly. -/
theorem original_logarithmic_strip_limit {d : ℕ → ℝ} (c q₀ L : ℝ) (cp : 0<c) (qp : 0<q₀)
    (large : 1+16*c/q₀<L) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (S : ∀ n,Finset (Fin n)) (k : ℕ → ℕ) (rank : ∀ᶠ n in atTop,k n≤cutoff L n (d n)) (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun n =>
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
      let R := (n:ℝ)/(d n^3*(log n)^2)
      let w := sqrt (n/((ν n).real {2}*d n^3))
      P.real {z | ∃ t : ℕ, |(t:ℝ)-k n|≤R ∧ ε*w< |centeredCount (S n) (ν n) (μ n) t z-centeredCount (S n) (ν n) (μ n) (k n) z|})
      atTop (𝓝 0) := by
  let K := 128*(1+8*L)
  have grows := (component_window_rates pos lower upper).1
  have logs := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have vanish : Tendsto (fun n : ℕ => ((log (n:ℝ))^2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,zero_pow (by decide : 2≠0),Function.comp_apply] using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp logs).pow 2
  have price := vanish.const_mul (K/ε^2)
  rw [mul_zero] at price
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ price
  filter_upwards [grows.eventually (original_unclipped_strip_price c q₀ L cp qp large),window_fifth_power grows upper,
    logs.eventually_ge_atTop 1,pos,atoms,edge,rank,eventually_gt_atTop (0:ℕ)] with n bd n5 lg dp ha rate rk nz
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have lp : 1≤L := by linarith only [large,div_pos (mul_pos (by norm_num : (0:ℝ)<16) cp) qp]
  have qpos := qp.trans_le ha.2.2
  let q := (ν n).real {2}
  let w := sqrt (n/(q*d n^3))
  let R := (n:ℝ)/(d n^3*(log n)^2)
  have wp : 0<w := sqrt_pos.mpr (div_pos np (mul_pos qpos (pow_pos dp _)))
  have lgp := zero_lt_one.trans_le lg
  have Rpos : 0≤R := div_nonneg np.le (mul_nonneg (pow_nonneg dp.le _) (sq_nonneg _))
  have cap : R≤L*n/(d n)^3 := by
    have le := div_le_div_of_nonneg_left np.le (pow_pos dp 3) (le_mul_of_one_le_right (pow_nonneg dp.le 3) (one_le_pow₀ (n:=2) lg))
    exact le.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left np.le lp) (pow_nonneg dp.le 3))
  have b := bd n n5 (ν n) (μ n) ha.1 ha.2.1 ha.2.2 rate (S n) (k n) rk R (ε*w) Rpos cap (mul_pos ep wp)
  apply b.trans
  have sq : w^2=(n:ℝ)/(q*d n^3) := sq_sqrt (div_nonneg np.le (mul_nonneg qpos.le (pow_nonneg dp.le _)))
  have id : K*R/(ε*w)^2=(K/ε^2)*((log n)^2)⁻¹*q := by
    apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero ep.ne' wp.ne'))).mpr
    dsimp only [R]; rw [mul_pow,sq,inv_eq_one_div]
    ring_nf
    calc _ = (K*(n:ℝ)*(d n)⁻¹^3*(log n)⁻¹^2) := by ring
         _ = _ := by
           have qi : q*q⁻¹=1 := mul_inv_cancel₀ qpos.ne'
           have ei : ε^2*(ε⁻¹)^2=1 := by rw [←mul_pow,mul_inv_cancel₀ ep.ne',one_pow]
           linear_combination (norm := ring_nf) -(K*(n:ℝ)*(d n)⁻¹^3*(log n)⁻¹^2) * (qi) - (K*(n:ℝ)*(d n)⁻¹^3*(log n)⁻¹^2*q*q⁻¹) * (ei)
  rw [show 128*(1+8*L)=K from rfl,id]
  apply mul_le_of_le_one_right _ (show q≤1 from measureReal_le_one)
  dsimp only [K]; positivity

end GTAll.ERCenter
