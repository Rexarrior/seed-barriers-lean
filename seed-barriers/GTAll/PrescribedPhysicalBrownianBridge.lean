import GTAll.PrescribedPhysicalGaussianBridge
import GTAll.PrescribedBrownianBridgePrice
import GTAll.PrescribedBrownianCutRoom

namespace GTAll.ClockMargins
open MeasureTheory Finset Filter Topology Set Real GTAll.Clocks GTAll.Prescribed GTAll.ClockQueue GTAll.ERCenter
local instance brownBridgeSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance brownBridgeSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The dyadic estimate on the actual pairing process in the signed
Brownian window. Radius and budget ranges are uniform. The upper time
may be any sufficiently small time, even below the starting time. -/
theorem physical_brownian_bridge (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) :
    ∃ ε>0,∃ lo>0,∃ Z>0,∀ᶠ d : ℝ in atTop,∀ (n k : ℕ) [Nonempty (Fin (endCount k))],0<n →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))), (∀ i,0<j i) →
      mean (fun i => (j i:ℝ))=d → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → 4*d^4≤n →
    ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    let g := thresholdCDF ν
    let A := K j d g
    let B := b j d g
    let u := brownianClockUnit n A
    let a₀ := brownianSeedUnit n A
    ∀ a : ℕ,∀ ha : a≤Fintype.card (Fin n),0<a → ∀ X≥0,∀ (H R r : ℝ),
      (a:ℝ)≤X*a₀ → |B*a₀|≤H → max 1 (16*H)≤R → r≤ε/d → 16*r≤1/2 →
      (inputLaw j (fun _ => ν) a ha).real {s | stopped idx s∈Ioc (R*u) r}≤
        Z*((2+(2*|C|+1)*X)/R^3+(1/lo)/(a₀*R^2)+1/((d*a₀)^2*R^4)) := by
  obtain ⟨ε,δ,ep,δp,mar⟩ := original_intermediate_margins c C q β qp βp βq β1
  obtain ⟨lo,_,_,lp,_,_,coef⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  let cost := 2*exponentialSquarePrice*(16*exp (4*(1:ℝ)))^2
  let Z := 2*((9/δ^2)*(2*cost+4358160))
  have priced : 0≤exponentialSquarePrice := by
    unfold exponentialSquarePrice
    have e := tsum_nonneg (fun j : ℕ => show 0≤((j:ℝ)^2+1)*exp (-1)^j by positivity)
    linarith
  have zp : 0<Z := by dsimp only [Z,cost]; positivity
  refine ⟨ε,ep,lo,lp,Z,zp,?_⟩
  filter_upwards [mar,coef,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (|C|^2)] with d margin model d1 big
  intro n k inst nz j idx jp avg env sparse ν instν zero one two g A B u a₀ a ha aPos X Xn H R r seeds deficit radius cut early
  have nr : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_one.trans_le d1
  have coeff := model n nz j jp avg env ν zero one two
  have kp := (mul_pos lp (sq_pos_of_pos dp)).trans_le coeff.1
  obtain ⟨ap,up,ku,nu,_⟩ := brownian_units nr kp
  have R1 := (le_max_left _ _).trans radius
  have hp : 0<R*u := mul_pos (zero_lt_one.trans_le R1) up
  have cap (i) : (j i:ℝ)≤2*d := by
    have bnd := sqrt_le_sqrt big
    rw [sqrt_sq (abs_nonneg C)] at bnd
    have v := mul_le_mul_of_nonneg_right ((le_abs_self C).trans bnd) (sqrt_nonneg d)
    rw [mul_self_sqrt dp.le] at v
    linarith only [(abs_le.mp (env i)).2,v]
  have thin : ν.real {1}*d≤1 := by rw [one,div_mul_cancel₀ _ dp.ne']; linarith only [div_nonneg cp.le dp.le]
  have det := (margin n nz j jp avg env ν zero one two a (Nat.cast_nonneg _)).1
  have actual (s : ℝ) (hs : s∈Icc (R*u) r) : δ*n*d*A*s^2≤testDrift (k:=k) j (fun _ => ν) a s := by
    have sn := hp.le.trans hs.1
    have start := (mul_le_mul_of_nonneg_right radius up.le).trans hs.1
    have lower := (brownian_cut_margin_and_budget nr kp ap up ku nu deficit start
      (by linarith only [hs.2,early]) ap.le).1
    have upper : hitProb s≤ε/d := (show hitProb s≤s by simpa [hitProb] using parameter_lipschitz (le_refl (0:ℝ)) sn).trans (hs.2.trans cut)
    rw [(prescribed_original_clock_drift nz j idx dp avg ν a sn).2]
    exact det s sn lower upper
  have raw := original_dyadic_stop_union j idx ν zero a ha aPos jp nz dp kp δp hp early cap avg thin
    (by linarith only [early] : r≤1) actual
  have cnt := brownian_occupied_classes j d1 nr kp coeff.2.1 sparse env
  have pay := brownian_dyadic_price nr d1 kp lp coeff.1 R1 (Nat.cast_nonneg (Finset.univ.image j).card)
    (Nat.cast_nonneg a) (by positivity : 0≤2*|C|+1) Xn cnt seeds
  letI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν) i) := instν
  letI : IsProbabilityMeasure (inputLaw j (fun _ => ν) a ha) := input_probability j (fun _ => ν) a ha
  refine le_trans ?_ (raw.trans ?_)
  · exact measureReal_mono (fun _ hs => ⟨hs.1.le,hs.2⟩) (measure_ne_top (inputLaw j (fun _ => ν) a ha) _)
  · convert mul_le_mul_of_nonneg_left pay zp.le using 1; dsimp only [Z,cost,u,a₀]; ring
end GTAll.ClockMargins
