import GTAll.PrescribedProportionalDeficiency
namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Finset

theorem binomial_deficiency_at_most_one {n : ℕ} (j : Fin n → ℕ) (β : ℝ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] : binomialDeficiency j β ν≤1 := by
  letI : IsProbabilityMeasure (GTAll.Clocks.lifetime.map (GTAll.Clocks.expired (GTAll.ClockMargins.clockTime β))) :=
    isProbabilityMeasure_map (GTAll.Clocks.expired_measurable _).aemeasurable
  letI (k : ℕ) : IsProbabilityMeasure (GTAll.Endpoints.marksLaw k (GTAll.ClockMargins.clockTime β)) :=
    isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  by_cases h : n=0
  · subst n; simp [binomialDeficiency]
  · have hp : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ hp).mpr
    simp only [one_mul]
    calc _ ≤ ∑ _ : Fin n,(1:ℝ) := sum_le_sum (fun _ _ => measureReal_le_one)
         _ = _ := by simp

/-- The printed limsup deficiency criterion leaves a fixed positive margin
above the half target. It pays the conditional endpoint exponent under the
same degree sparsity as the physical window. -/
theorem half_residual_target_room (d η : ℕ → ℝ) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (ub : ∀ n,η n≤1) (gap : limsup η atTop < 1/2) :
    ∃ e : ℝ,0<e ∧ Tendsto (fun n : ℕ => (n:ℝ)*e^2/(d n)^2) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop,⌈(1/2:ℝ)*n⌉₊≤⌈(n:ℝ)-n*η n-n*e⌉₊ := by
  obtain ⟨b,low,high⟩ := exists_between gap
  let e := 1/2-b
  have ep : 0<e := sub_pos.mpr high
  have ev := eventually_lt_of_limsup_lt low (isBoundedUnder_of_eventually_le (.of_forall ub))
  have d2 := (tendsto_pow_atTop (by decide : 2≠0)).comp dg
  have size : Tendsto (fun n : ℕ => (n:ℝ)/(d n)^2) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ d2
    filter_upwards [dg.eventually_gt_atTop 0,sparse.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop (0:ℕ)] with n dp sm hn
    have np : 0<(n:ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
    change (d n)^2*(d n)^2≤(n:ℝ)
    nlinarith only [(div_lt_iff₀ np).mp sm]
  refine ⟨e,ep,(size.atTop_mul_const (sq_pos_of_pos ep)).congr (fun n => ?_),?_⟩
  · change n/(d n)^2*e^2=(n:ℝ)*e^2/(d n)^2
    ring
  · filter_upwards [ev] with n cost
    apply Nat.ceil_mono
    have bound := mul_le_mul_of_nonneg_left cost.le (Nat.cast_nonneg (α:=ℝ) n)
    dsimp only [e]
    linarith only [bound]
end GTAll.Prescribed
