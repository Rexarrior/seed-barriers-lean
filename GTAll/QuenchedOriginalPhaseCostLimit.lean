import GTAll.QuenchedOriginalPhaseBridge
import GTAll.DeadlineMaskRates
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Marks GTAll.Energy GTAll.Revealment
open Classical
attribute [local instance 2000] originalPhaseBridgeFinEq
attribute [local instance] seedBridgeMeas seedBridgeDisc
set_option maxHeartbeats 1450000

private theorem bounded_probability_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℝ) (K : ℝ) (kn : 0≤K) (cap : ∀ x,F x≤K) : (∫ x,F x ∂μ)≤K := by
  by_cases i : Integrable F μ
  · exact (integral_mono i (integrable_const K) cap).trans_eq (by simp)
  · simpa only [integral_undef i] using kn

theorem observed_bridge_phase_le_four {n : ℕ} (z : ReferenceInput n)
    (budget : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,budget r H≤n)
    (ord scan : Equiv.Perm (Fin n)) (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
      H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (c d q A B J K₀ a₀ C₀ C_m t v : ℝ) (edge : d/n<1) :
    (observedBridgeCosts z budget kn ord scan walk c d q A B J K₀ a₀ C₀ C_m t v edge).1≤4 := by
  haveI {k : ℕ} (valid : k≤n) : IsProbabilityMeasure (fixedSeedLaw valid) := by unfold fixedSeedLaw; infer_instance
  unfold observedBridgeCosts
  dsimp only
  apply bounded_probability_integral _ _ _ (by norm_num)
  intro S
  unfold physicalBridgeCosts
  dsimp only
  apply bounded_probability_integral _ _ _ (by norm_num)
  intro y
  exact (pow_le_pow_left₀ (norm_nonneg _) (phase_distance_cap ..) 2).trans_eq (by norm_num)

/-- The one-copy bridge cost used by the conditional Jensen estimate has
vanishing expectation on the original threshold/edge law, uniformly in the
choice of the frozen budget and orders made before sampling the free edges. -/
theorem original_phase_bridge_cost_vanishes {d : ℕ → ℝ} {qmin c B J K₀ A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Ap : 0<A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ qmin≤(ν n).real {2})
    (budget : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ n r H,budget n r H≤n)
    (ord scan : ∀ n,Equiv.Perm (Fin n)) (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
      H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (t : ℝ) :
    let P := referenceEnvironmentLaw ν μ
    let cost (i : EnvironmentPoint) := if h : d i.1/i.1<1 then
      (observedBridgeCosts i.2 (budget i.1) (kn i.1) (ord i.1) (scan i.1) (walk i.1) c (d i.1) ((ν i.1).real {2})
        A B J K₀ a₀ C₀ C_m t 1 h).1 else 0
    (∀ i,cost i∈Set.Icc (0:ℝ) 4) ∧ Tendsto (fun n => ∫ e,cost ⟨n,e⟩ ∂P n) atTop (𝓝 0) := by
  intro P cost
  have range (i) : cost i∈Set.Icc (0:ℝ) 4 := by
    dsimp only [cost]
    split
    · exact ⟨(observed_bridge_costs_nonnegative ..).1,observed_bridge_phase_le_four ..⟩
    · exact ⟨le_rfl,by norm_num⟩
  refine ⟨range,?_⟩
  obtain ⟨G,_,C,_,c₇,_,c₈,_,decay,row⟩ := original_observed_phase_bridge (C₀:=C₀) qp cp Bp Jp Kp Ap small smallc cm largeB chooseJ pos lower upper
  have logl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have beta := ((tendsto_inv_atTop_zero.comp logl).pow 2).add (((deadline_mask_small_terms 1 pos lower upper).1).pow 2)
  have eta := decay 0
  simp only [pow_zero,one_mul] at eta
  have lim := (beta.const_mul (t^2*G)).add (eta.const_mul 4)
  simp only [zero_pow (by decide : 2≠0),add_zero,mul_zero,pow_one,div_pow,inv_pow] at lim
  apply squeeze_zero' (.of_forall (fun n => integral_nonneg (fun e => (range ⟨n,e⟩).1))) _ lim
  filter_upwards [row,atoms] with n h atms
  have zero : ν n {0}=0 := (ENNReal.toReal_eq_zero_iff _).mp atms.1 |>.resolve_right (measure_ne_top _ _)
  have poslab : ∀ᵐ a ∂ν n,0<a := ae_iff_of_countable.mpr fun v hv => Nat.pos_of_ne_zero (fun he => hv (he ▸ zero))
  obtain ⟨hp,bound,_⟩ := h ν μ poslab atms.2 (budget n) (kn n) (ord n) (scan n) (walk n) t 1 zero_lt_one
  simpa only [cost,dif_pos hp,Function.comp_apply,one_div,inv_pow] using bound
end GTAll.Service
