import GTAll.PrescribedWindowGaussianFree

namespace GTAll.ClockMargins
open Filter Topology MeasureTheory GTAll.Clocks GTAll.Pairing

/-- The extra end at extinction costs exactly one in the physical sandwich.
Keep it inside the crossing event when passing from the moment estimate. -/
theorem crossing_of_square_price {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (square : Integrable (fun z => (V z)^2) P) {σ e b : ℝ}
    (sp : 0<σ) (ep : 0<e) (one : 2≤e*σ)
    (price : (∫ z,(V z)^2 ∂P)/σ^2<b*e^2/4) : P.real {z | e≤(V z+1)/σ}<b := by
  let E := {z | (e*σ/2)^2≤(V z)^2}
  have sub : {z | e≤(V z+1)/σ}⊆E := by
    intro z h
    change e≤(V z+1)/σ at h
    have hg := (le_div_iff₀ sp).mp h
    have left : 0≤e*σ/2 := (half_pos (mul_pos ep sp)).le
    have right : e*σ/2≤V z := by linarith only [hg,one]
    exact pow_le_pow_left₀ left right 2
  have pay := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun z => (V z)^2) (.of_forall fun z => sq_nonneg _) square ((e*σ/2)^2)
  change (e*σ/2)^2*P.real E≤_ at pay
  have bound := pay.trans_lt ((div_lt_iff₀ (sq_pos_of_pos sp)).mp price)
  apply (measureReal_mono (μ:=P) sub).trans_lt
  apply (lt_of_mul_lt_mul_left _ (by positivity : 0≤e^2*σ^2))
  linarith only [bound]

/-- Uniform convergence in probability of the actual random safety radius
e_n=(V+1)/σ of eq:pw-sandwich. The physical pairing, all thresholds and
seed budgets are quantified after the single eventual size threshold. -/
theorem physical_safety_radius_vanishes {d t : ℕ → ℝ} (dg : Tendsto d atTop atTop)
    (tp : ∀ᶠ n in atTop,0<t n) (small : Tendsto t atTop (𝓝 0))
    (many : Tendsto (fun n : ℕ => n*t n) atTop atTop) :
    ∀ e>0,∀ b>0,∀ᶠ n : ℕ in atTop,∀ k : ℕ,[Nonempty (Fin (endCount k))] →
      ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
      (endCount k:ℝ)=n*d n → ∀ (ν : Fin n → Measure ℕ),[∀ i,IsProbabilityMeasure (ν i)] →
      ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      (a : ℕ) (ha : a≤Fintype.card (Fin n)),
      (inputLaw j ν a ha).real {z | e≤(freeEndMaximum j idx (clockTime (16*t n)) z+1)/(d n*Real.sqrt (n*t n))}<b := by
  intro e ep b bp
  have cost := gaussian_free_collapse dg tp small many (b*e^2/4) (by positivity)
  filter_upwards [cost,tp,many.eventually_ge_atTop 1,dg.eventually_ge_atTop (2/e),
    small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))] with n h tn wide big early
  intro k _ j idx mass ν _ _ _ a ha
  let σ := d n*Real.sqrt (n*t n)
  have dp := (div_pos (by norm_num : (0:ℝ)<2) ep).trans_le big
  have s1 : 1≤Real.sqrt (n*t n) := (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt wide)
  have sp : 0<σ := mul_pos dp (zero_lt_one.trans_le s1)
  have lower : 2≤e*σ := by
    have ed := (div_le_iff₀ ep).mp big
    have ds := le_mul_of_one_le_right dp.le s1
    dsimp only [σ]
    linarith only [mul_le_mul_of_nonneg_left ds ep.le,ed]
  have r := clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) tn.le)
    (show 16*t n≤1/2 by linarith only [early]) (by norm_num : (1/2:ℝ)<1)
  have integr := (free_end_maximum_second_moment j idx ν a ha r.1 (le_refl _)).1
  apply crossing_of_square_price (inputLaw j ν a ha) _ integr sp ep lower
  have sq : σ^2=(n:ℝ)*d n^2*t n := by
    dsimp [σ]; rw [mul_pow,Real.sq_sqrt (zero_le_one.trans wide)]; ring
  rw [sq]
  exact h k j idx mass ν a ha

end GTAll.ClockMargins
