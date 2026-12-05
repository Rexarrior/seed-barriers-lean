import GTAll.PrescribedOriginalMeshPrice
namespace GTAll.Prescribed
open Set MeasureTheory Filter Topology GTAll.Clocks

/-- Compact equicontinuity in probability for the physical ordinary field.
The mesh is fixed before the size, and its choice and the size cutoff
work for every deterministic seed set simultaneously. -/
theorem original_compact_field_modulus
    (j : ∀ n,Fin n → ℕ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    {d K : ℕ → ℝ} {lo : ℝ} (lp : 0<lo) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0))
    (coef : ∀ᶠ n in atTop,lo*(d n)^2≤K n ∧ K n≤4*(d n)^2)
    (caps : ∀ᶠ n in atTop,(∀ i,(j n i:ℝ)≤2*d n) ∧ (ν n).real {1}*d n≤1)
    {R ε η : ℝ} (rp : 0<R) (ep : 0<ε) (hp : 0<η) :
    ∃ N : ℕ,0<N ∧ ∀ᶠ n : ℕ in atTop,∀ S : Finset (Fin n),
      let u := brownianClockUnit n (K n)
      let a := brownianSeedUnit n (K n)
      let F ω (t : ℝ) := ordinaryField (j n) S (ν n) (t*u) ω
      (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real
        {ω | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N ∧ ε*(d n*a)≤|F ω t-F ω s|}<η := by
  let C := 192/(ε/2)^4
  have cp : 0<C := by dsimp only [C]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (C*(256*R^2)/(η/2)))
  have posN := (le_max_left _ _).trans_lt hN
  have Np : 0<N := by exact_mod_cast posN
  have room := (div_lt_iff₀ (half_pos hp)).mp ((le_max_right _ _).trans_lt hN)
  have last : C*(256*R^2/N)<η/2 := by
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ posN).mpr (room.trans_eq (mul_comm _ _))
  let a (n : ℕ) := brownianSeedUnit n (K n)
  have az : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (brownian_scales lp dg sparse coef).1
  have small := (az.pow 2).const_mul (C*(64*R))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at small
  refine ⟨N,Np,?_⟩
  filter_upwards [small.eventually (gt_mem_nhds (half_pos hp)),coef,caps,dg.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n tiny kc cap dp nz
  intro S
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have kp := (mul_pos lp (sq_pos_of_pos dp)).trans_le kc.1
  have raw := original_brownian_mesh_price (j n) S (ν n) np dp kp rp ep Np cap.1 cap.2
  have first : C*(64*R/(a n)^2)<η/2 := by
    simpa only [Function.comp_apply,div_eq_mul_inv,inv_pow,mul_assoc] using tiny
  apply raw.trans_lt
  change C*(_+_)<η
  rw [mul_add]
  linarith only [first,last]
end GTAll.Prescribed
