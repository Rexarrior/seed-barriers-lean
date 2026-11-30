import GTAll.PrescribedWindowFreeSecondMoment
import GTAll.ClockTileTimes

namespace GTAll.ClockMargins
open Filter Topology MeasureTheory GTAll.Pairing GTAll.Clocks

/-- Uniform o(1) second moment of the stopped physical free-end supremum in
Gaussian units on the clock interval through u₁₆. All seed budgets and input
laws are quantified after the size threshold, including arbitrary threshold atoms. -/
theorem gaussian_free_collapse {d t : ℕ → ℝ} (dg : Tendsto d atTop atTop)
    (tp : ∀ᶠ n in atTop,0<t n) (small : Tendsto t atTop (𝓝 0))
    (many : Tendsto (fun n : ℕ => n*t n) atTop atTop) :
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,∀ k : ℕ,[Nonempty (Fin (endCount k))] →
      ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
      (endCount k:ℝ)=n*d n → ∀ (ν : Fin n → Measure ℕ),[∀ i,IsProbabilityMeasure (ν i)] →
      ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      (a : ℕ) (ha : a≤Fintype.card (Fin n)),
      (∫ z,(freeEndMaximum j idx (clockTime (16*t n)) z)^2 ∂inputLaw j ν a ha)/(n*(d n)^2*t n)<ε := by
  let C := 2*exponentialSquarePrice*(16*Real.exp 4)^2
  have c0 : 0≤C := by
    have pos := tsum_nonneg (fun j : ℕ => show 0≤((j:ℝ)^2+1)*Real.exp (-1)^j by positivity)
    have price : 0≤exponentialSquarePrice := by unfold exponentialSquarePrice; linarith
    dsimp only [C]; positivity
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have inv₂ := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp many
  have lim := ((inv.const_mul 32).add inv₂).const_mul C
  simp only [mul_zero,zero_add] at lim
  intro ε ep
  filter_upwards [dg.eventually_ge_atTop 1,tp,small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32)),
    lim.eventually (gt_mem_nhds ep),eventually_gt_atTop (0:ℕ)] with n d1 tpos st tiny nz
  intro k _ j idx mass ν _ _ _ a ha
  have dp := zero_lt_one.trans_le d1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dn := mul_pos (mul_pos np (sq_pos_of_pos dp)) tpos
  let u := clockTime (16*t n)
  have h := clock_inverse (by positivity : 0≤16*t n) (by linarith only [st] : 16*t n≤1/2) (by norm_num : (1/2:ℝ)<1)
  have up : u≤32*t n := h.2.2.trans_eq (by ring)
  have U : u≤1 := by linarith only [up,st]
  have p := (free_end_maximum_second_moment j idx ν a ha h.1 U).2
  change (∫ z,(freeEndMaximum j idx u z)^2 ∂inputLaw j ν a ha) ≤ (2*exponentialSquarePrice*(16*Real.exp (4*1))^2)*((endCount k:ℝ)*u+1) at p
  rw [mul_one,mass] at p
  apply lt_of_le_of_lt _ tiny
  change _≤ C*(32*(d n)⁻¹+((n:ℝ)*t n)⁻¹)
  apply (div_le_iff₀ dn).mpr
  apply p.trans
  have up' := mul_le_mul_of_nonneg_left up (mul_nonneg np.le dp.le)
  have sq := one_le_pow₀ (n:=2) d1
  calc C*((n:ℝ)*d n*u+1) ≤ C*(n*d n*(32*t n)+(d n)^2) :=
          mul_le_mul_of_nonneg_left (add_le_add up' sq) c0
       _ = _ := by field_simp [dp.ne',np.ne',tpos.ne']; ring

end GTAll.ClockMargins
