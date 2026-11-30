import GTAll.PrescribedWindowOriginalMargins
import GTAll.PrescribedWindowTrueClockDrift
import GTAll.PrescribedGaussianBridgePayment

namespace GTAll.ClockMargins
open MeasureTheory Finset Filter Topology Set Real GTAll.Clocks GTAll.Prescribed GTAll.ClockQueue GTAll.ERCenter
local instance bridgeSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance bridgeSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Gaussian bridge price on the actual pairing exploration, for every
admissible intermediate horizon. All margin and dyadic estimates are
discharged from the physical model. The supplied budget enclosure is
the one furnished by gaussian_seed_budget for bounded coordinates. -/
theorem physical_gaussian_bridge (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β) (βq : β<q) (β1 : β<1) :
    ∃ ε>0,∃ Z>0,∀ᶠ d : ℝ in atTop,∀ (n k : ℕ) [Nonempty (Fin (endCount k))],0<n →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))), (∀ i,0<j i) →
      mean (fun i => (j i:ℝ))=d → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) →
    ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    let g := thresholdCDF ν
    let K' := K j d g
    let b' := b j d g
    let Λ := n*b'^3/K'
    let h := clockTime (16*(b'/K'))
    ∀ a : ℕ,∀ ha : a≤Fintype.card (Fin n),0<a → ∀ (Cₛ r : ℝ),
      0<b' → (a:ℝ)≤Cₛ*n*b'^2/K' → 16*(b'/K')≤1/2 → r≤ε/d → 16*r≤1/2 →
      (inputLaw j (fun _ => ν) a ha).real {s | stopped idx s∈Ioc h r}≤
        Z*(((1+d⁻¹)+(d^2/K')*b'+Cₛ*(Finset.univ.image j).card*b')/Λ+b'^2/(d^2*Λ^2)) := by
  obtain ⟨ε,δ,ep,δp,mar⟩ := original_intermediate_margins c C q β qp βp βq β1
  obtain ⟨κ,_,_,κp,_,_,coef⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  let A := 2*exponentialSquarePrice*(16*exp (4*(1:ℝ)))^2
  let Z := 2*((9/δ^2)*(2*A+4358160))
  have priced : 0≤exponentialSquarePrice := by
    unfold exponentialSquarePrice
    have e := tsum_nonneg (fun j : ℕ => show 0≤((j:ℝ)^2+1)*exp (-1)^j by positivity)
    linarith
  have zp : 0<Z := by dsimp only [Z,A]; positivity
  refine ⟨ε,ep,Z,zp,?_⟩
  filter_upwards [mar,coef,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (|C|^2)] with d margin model d1 big
  intro n k inst nz j idx jp avg env ν instν zero one two g K' b' Λ h a ha ap Cₛ r bp seeds early cut endtime
  have nr : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_one.trans_le d1
  have kp := (mul_pos κp (sq_pos_of_pos dp)).trans_le ((model n nz j jp avg env ν zero one two).1)
  have pos : 0<b'/K' := div_pos bp kp
  have inv := clock_inverse (mul_nonneg (by norm_num : (0:ℝ)≤16) pos.le) early (by norm_num : (1/2:ℝ)<1)
  have lower : 16*(b'/K')≤h := by
    have v : hitProb h≤h := by simpa [hitProb] using parameter_lipschitz (le_refl (0:ℝ)) inv.1
    exact inv.2.1.symm.trans_le v
  have hp : 0<h := (mul_pos (by norm_num : (0:ℝ)<16) pos).trans_le lower
  have cap (i) : (j i:ℝ)≤2*d := by
    have bnd := sqrt_le_sqrt big
    rw [sqrt_sq (abs_nonneg C)] at bnd
    have v := mul_le_mul_of_nonneg_right ((le_abs_self C).trans bnd) (sqrt_nonneg d)
    rw [mul_self_sqrt dp.le] at v
    linarith only [(abs_le.mp (env i)).2,v]
  have thin : ν.real {1}*d≤1 := by rw [one,div_mul_cancel₀ _ dp.ne']; linarith only [div_nonneg cp.le dp.le]
  have det := (margin n nz j jp avg env ν zero one two a (Nat.cast_nonneg _)).1
  have actual (u : ℝ) (hu : u∈Icc h r) : δ*n*d*K'*u^2≤testDrift (k:=k) j (fun _ => ν) a u := by
    have un := hp.le.trans hu.1
    have lo : 16*(b'/K')≤hitProb u := inv.2.1.symm.trans_le
      (show hitProb h≤hitProb u from sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hu.1)) 1)
    have hi : hitProb u≤ε/d := (show hitProb u≤u by simpa [hitProb] using parameter_lipschitz (le_refl (0:ℝ)) un).trans (hu.2.trans cut)
    rw [(prescribed_original_clock_drift nz j idx dp avg ν a un).2]
    apply det u un _ hi
    rw [max_eq_left bp.le]
    change 8*b'/K'≤hitProb u
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ)≤16) pos.le).trans lo
  have raw := original_dyadic_stop_union j idx ν zero a ha ap jp nz dp kp δp hp endtime cap avg thin
    (by linarith only [endtime] : r≤1) actual
  have pay := gaussian_bridge_price_at_start nr dp kp bp (Nat.cast_nonneg (Finset.univ.image j).card)
    (Nat.cast_nonneg a) (show b'/K'≤h by linarith only [lower,pos]) seeds
  letI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν) i) := instν
  letI : IsProbabilityMeasure (inputLaw j (fun _ => ν) a ha) := input_probability j (fun _ => ν) a ha
  refine le_trans ?_ (raw.trans ?_)
  · exact measureReal_mono (fun _ hs => ⟨hs.1.le,hs.2⟩) (measure_ne_top (inputLaw j (fun _ => ν) a ha) _)
  · convert mul_le_mul_of_nonneg_left pay zp.le using 1; dsimp only [Z,A,Λ,K',g,b']; ring
end GTAll.ClockMargins
