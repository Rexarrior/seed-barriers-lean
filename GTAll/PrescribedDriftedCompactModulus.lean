import GTAll.PrescribedOriginalCompactModulus
import GTAll.PrescribedBrownianFiniteCharacteristic
import Mathlib.Topology.UniformSpace.HeineCantor
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory GTAll.Clocks Real

/-- The normalized original ordinary field plus any fixed continuous
drift is equicontinuous in probability in the real time variable.
The mesh works simultaneously for all deterministic exact seed identities. -/
theorem original_drifted_compact_modulus (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (growth : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := K (j n) (d n) (GTAll.ERCenter.thresholdCDF (ν n))
    let a (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    ∀ R : ℝ,0<R → ∀ g : ℝ → ℝ,ContinuousOn g (Icc 0 R) → ∀ ε>0,∀ η>0,
    ∃ N : ℕ,0<N ∧ ∀ᶠ n in atTop,∀ S : Finset (Fin n),
      let F (z : ∀ i,(Fin (j n i) → ℝ)×ℕ) (s : ℝ) := (d n*a n)⁻¹*ordinaryField (j n) S (ν n) (s*u n) z+g s
      (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real
        {ω | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤R/N ∧ ε≤|F ω t-F ω s|}<η := by
  intro A a u R rp g gc ε ep η hp
  obtain ⟨k,_,_,kp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have band : ∀ᶠ n in atTop,k*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n h deg atms nz
    have mo := h n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) atms.1 atms.2.1 atms.2.2
    exact ⟨mo.1,mo.2.1⟩
  have caps : ∀ᶠ n in atTop,(∀ i,(j n i:ℝ)≤2*d n) ∧ (ν n).real {1}*d n≤1 := by
    filter_upwards [degrees,atoms,dg.eventually_gt_atTop 0,dg.eventually_ge_atTop (|C|^2)] with n deg atom dp big
    have bound := sqrt_le_sqrt big
    rw [sqrt_sq (abs_nonneg C)] at bound
    have r := mul_le_mul_of_nonneg_right ((le_abs_self C).trans bound) (sqrt_nonneg (d n))
    rw [mul_self_sqrt dp.le] at r
    refine ⟨fun i => by linarith only [(abs_le.mp (deg.2.2 i)).2,r],?_⟩
    rw [atom.2.1,div_mul_cancel₀ _ dp.ne']
    exact sub_le_self _ (div_nonneg cp.le dp.le)
  obtain ⟨N,np,osc⟩ := original_compact_field_modulus j ν kp dg growth band caps rp (half_pos ep) hp
  obtain ⟨δ,δp,drift⟩ := Metric.uniformContinuousOn_iff_le.mp (isCompact_Icc.uniformContinuousOn_of_continuous gc) (ε/2) (half_pos ep)
  obtain ⟨L,big⟩ := exists_nat_gt (max (R/δ) (N:ℝ))
  have nr : (N:ℝ)≤L := ((le_max_right _ _).trans_lt big).le
  have nl : N≤L := by exact_mod_cast nr
  have lp : 0<L := np.trans_le nl
  have lr : 0<(L:ℝ) := by exact_mod_cast lp
  have grid : R/L≤δ := (div_le_iff₀ lr).mpr (by linarith only [(div_lt_iff₀ δp).mp ((le_max_left _ _).trans_lt big)])
  have close : R/L≤R/N := div_le_div_of_nonneg_left rp.le (by exact_mod_cast np) nr
  refine ⟨L,lp,?_⟩
  filter_upwards [osc,dg.eventually_gt_atTop 0,(brownian_scales kp dg growth band).1.eventually_gt_atTop 0] with n raw dp ap
  intro S F
  let H ω t := ordinaryField (j n) S (ν n) (t*u n) ω
  have gp : 0<d n*a n := mul_pos dp ap
  apply lt_of_le_of_lt (measureReal_mono ?_) (raw S)
  rintro ω ⟨s,hs,t,ht,near,large⟩
  refine ⟨s,hs,t,ht,near.trans close,?_⟩
  have cont := drift t ht s hs (show dist t s≤δ by simpa only [Real.dist_eq] using near.trans grid)
  rw [Real.dist_eq] at cont
  have split : F ω t-F ω s=(d n*a n)⁻¹*(H ω t-H ω s)+(g t-g s) := by dsimp [F,H]; ring
  rw [split] at large
  have cost := large.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (inv_pos.mpr gp),←div_eq_inv_mul] at cost
  have bigDiff : ε/2≤|H ω t-H ω s|/(d n*a n) := by linarith only [cost,cont]
  exact (le_div_iff₀ gp).mp bigDiff
end GTAll.Prescribed
