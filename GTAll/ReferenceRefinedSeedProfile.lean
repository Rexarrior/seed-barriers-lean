import GTAll.QueueManuscriptProfile
import GTAll.QueueProfileIntegrable
import GTAll.ReferenceProfileMaskScale

namespace GTAll.Quenched
open Finset MeasureTheory Filter Topology Real GTAll.Clocks GTAll.Marks GTAll.Path
open Classical
local instance seedProfileSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance seedProfileDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] profileError ordinaryBlock ordinaryPower

/-- The last mask clause on the original countable environment and exact
conditional seed law. Both the budget and the gate may depend on the whole
revealed environment. The convergence is uniform over such choices. -/
theorem original_refined_seed_profile {d : ℕ → ℝ} {c B C₀ C_m : ℝ}
    (cp : 0<c) (bp : 0<B) (cn : 0≤C₀) (mp : 0<C_m)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ (N : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
      (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=d n/n → d n/n≤1 →
      ∀ (k : (Fin n → ℕ) × (Address N (Fin n) → Bool) → ℕ) (kn : ∀ z,k z≤n)
        (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool))),
      let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => μ))
      let G (z : (Fin n → ℕ) × (Address N (Fin n) → Bool)) := (graph z.2).induce {v | z.1 v=1}
      let X z S := running (profileError (ordinaryBlock z.1 (G z)) (d n/n) ((k z:ℝ)/n) S) ⌊B*n/(d n)^4⌋₊
      let τ := d n*(B*n/(d n)^4/(log n)^5)/C_m
      (∀ z∈A,|d n*(1-(Fintype.card (Ordinary z.1):ℝ)*(d n/n))-c|≤c/8 ∧
        ordinaryPower (G z) 2≤2*n/c ∧ ordinaryPower (G z) 3≤2*n*(d n)^2/c^3 ∧ (k z:ℝ)≤C₀*n/(d n)^4) →
      (∫ z in A,(seeds (k z) (by simpa only [Fintype.card_fin] using kn z)).real {S | τ≤X z S} ∂P)<ε := by
  intro ε ep
  obtain ⟨C,Cp,mean⟩ := manuscript_early_profile cp bp cn
  have tiny := (profile_mask_tolerance_limit bp pos lower upper).const_mul (C*C_m)
  rw [mul_zero] at tiny
  have dg := (component_window_rates pos lower upper).1
  have lg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ),dg.eventually_ge_atTop 1,lg.eventually_gt_atTop 0,
    tiny.eventually (gt_mem_nhds ep)] with n nz d1 lp small
  intro N ν _ μ _ edge p1 k kn A P G X τ band
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_one.trans_le d1
  have tp : 0<τ := by dsimp only [τ]; positivity
  let F z := ∫ S,X z S ∂seeds (k z) (by simpa only [Fintype.card_fin] using kn z)
  let Q z := (seeds (k z) (by simpa only [Fintype.card_fin] using kn z)).real {S | τ≤X z S}
  let M := max (max B C₀) (max (2/c) (2/c^3))
  have bM : B≤M := (le_max_left B C₀).trans (le_max_left _ _)
  have kM : C₀≤M := (le_max_right B C₀).trans (le_max_left _ _)
  have twoM : 2/c≤M := (le_max_left _ _).trans (le_max_right _ _)
  have threeM : 2/c^3≤M := (le_max_right _ _).trans (le_max_right _ _)
  have rank := (Nat.floor_le (by positivity : 0≤B*n/(d n)^4)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bM np.le) (pow_nonneg dp.le 4))
  have intF : IntegrableOn F A P := by
    apply integrable_physical_profile_on_band n N _ nz P k kn A dp (bp.le.trans bM) p1 rank
    intro z hz
    obtain ⟨_,two,three,budget⟩ := band z hz
    refine ⟨(div_le_iff₀ np).mpr ?_,two.trans ?_,three.trans ?_⟩
    · exact budget.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right kM np.le)
        (pow_nonneg dp.le 4)).trans_eq (by ring))
    · calc 2*(n:ℝ)/c = (2/c)*n := by ring
           _ ≤ M*n := mul_le_mul_of_nonneg_right twoM np.le
    · calc 2*(n:ℝ)*(d n)^2/c^3 = (2/c^3)*n*(d n)^2 := by ring
           _ ≤ M*n*(d n)^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right threeM np.le) (sq_nonneg _)
  have intQ : IntegrableOn Q A P := by
    apply (integrable_const (μ:=P.restrict A) (1:ℝ)).mono' (measurable_of_countable Q).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg : 0≤Q z)]
    exact measureReal_le_one
  have mark (z) : Q z≤F z/τ := by
    apply (le_div_iff₀ tp).mpr
    have m := mul_meas_ge_le_integral_of_nonneg
      (μ:=seeds (k z) (by simpa only [Fintype.card_fin] using kn z))
      (f:=X z) (.of_forall (fun S => running_nonneg _ _)) Integrable.of_finite τ
    simpa only [mul_comm τ] using m
  have total := mean n N nz ν μ d1 edge p1 k kn A band
  calc (∫ z in A,Q z ∂P) ≤ ∫ z in A,F z/τ ∂P :=
        integral_mono_ae intQ (intF.div_const τ) (.of_forall mark)
       _ = (∫ z in A,F z ∂P)/τ := integral_div τ F
       _ ≤ (C*(sqrt n/d n+n/(d n)^5+1))/τ := div_le_div_of_nonneg_right total tp.le
       _ = C*C_m*((sqrt n/d n+n/(d n)^5+1)/(d n*(B*n/(d n)^4/(log n)^5))) := by
        dsimp only [τ]; rw [div_div_eq_mul_div]; ring
       _ < ε := small
end GTAll.Quenched
