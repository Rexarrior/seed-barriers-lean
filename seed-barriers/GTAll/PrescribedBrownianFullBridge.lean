import GTAll.PrescribedPhysicalBrownianBridge
import GTAll.PrescribedEmptySeedStop
import GTAll.PrescribedWindowEarlySurvivalLimit
namespace GTAll.Prescribed
open Filter Topology Real Set MeasureTheory GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins
local instance brownFullSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance brownFullSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Equation (pw-brownbridge) with the sixth-root upper endpoint of the
paper. One constant works simultaneously for all admissible radii and
seed counts, including zero, once a bound on the seed coordinate is fixed. -/
theorem original_brownian_full_bridge (c C q β : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (deg : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (sparse : Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0)) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let a₀ (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let h (n : ℕ) := (A n*((d n)^2+log ((n:ℝ)+2))/n)^((6:ℝ)⁻¹)/A n
    ∀ X≥0,∃ Z>0,∀ᶠ n : ℕ in atTop,∀ R : ℝ,max 1 (16*|B n*a₀ n|)≤R →
      ∀ a : ℕ,∀ ha : a≤Fintype.card (Fin n),(a:ℝ)≤X*a₀ n →
      (inputLaw (j n) (fun _ => ν n) a ha).real
        (passedPhysicalHorizon (idx n) (R*u n) \ passedPhysicalHorizon (idx n) (h n)) ≤
      Z*(1/R^3+(1/a₀ n)/R^2+(1/(d n*a₀ n)^2)/R^4) := by
  intro A B a₀ u h X Xn
  obtain ⟨ε,ep,lo,lp,Y,Yp,finite⟩ := physical_brownian_bridge c C q β cp qp βp βq β1
  obtain ⟨l,_,_,lpos,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have coeff : ∀ᶠ n in atTop,l*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,deg,atoms,eventually_gt_atTop (0:ℕ)] with n pr dl laws nz
    have cfs := pr n nz (j n) dl.1 dl.2.1 dl.2.2 (ν n) laws.1 laws.2.1 laws.2.2
    exact ⟨cfs.1,cfs.2.1⟩
  have small := (physical_bridge_start_small lpos (by norm_num : (0:ℝ)<4) dg sparse coeff).2
  let U := 3+(2*|C|+1)*X+1/lo
  have up : 0<U := by dsimp only [U]; positivity
  refine ⟨Y*U,mul_pos Yp up,?_⟩
  filter_upwards [dg.eventually finite,coeff,deg,atoms,dg.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ),
    sparse.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),small.eventually (gt_mem_nhds (lt_min ep (by norm_num : (0:ℝ)<1/32)))] with n pr kc dl law d1 nz pop cutoff
  change (d n)^2*h n<min ε (1/32) at cutoff
  intro R rad a ha coord
  have dp := zero_lt_one.trans_le d1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have kp := (mul_pos lpos (sq_pos_of_pos dp)).trans_le kc.1
  obtain ⟨ap,un,_⟩ := brownian_units np kp
  have rp := zero_lt_one.trans_le ((le_max_left _ _).trans rad)
  have budget : 4*(d n)^4≤n := by linarith only [(div_lt_iff₀ np).mp pop]
  have hn : 0≤h n := by
    dsimp only [h]
    exact div_nonneg (rpow_nonneg (div_nonneg (mul_nonneg kp.le (add_nonneg (sq_nonneg _) (log_nonneg (by linarith only [np])))) np.le) _) kp.le
  have e : h n≤ε/d n := (le_div_iff₀ dp).mpr (by
    have d2 : d n≤(d n)^2 := by nlinarith only [mul_le_mul_of_nonneg_right d1 dp.le]
    linarith only [(lt_min_iff.mp cutoff).1,mul_le_mul_of_nonneg_right d2 hn])
  have e' : 16*h n≤1/2 := by
    have small' := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) d1) hn
    linarith only [(lt_min_iff.mp cutoff).2,small']
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,dl.1 i⟩⟩⟩
  let P := inputLaw (j n) (fun _ => ν n) a ha
  have setId : passedPhysicalHorizon (idx n) (R*u n) \ passedPhysicalHorizon (idx n) (h n)=
      {s | stopped (idx n) s∈Ioc (R*u n) (h n)} := by
    ext s
    simp only [passedPhysicalHorizon,Set.mem_diff,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount (k n)))),not_lt,Set.mem_Ioc]
  rw [setId]
  by_cases az : a=0
  · subst a
    have null := ae_iff.mp (original_empty_seed_stops (j n) (idx n) (ν n) law.1)
    have empty : P.real {s | stopped (idx n) s∈Ioc (R*u n) (h n)}=0 := by
      apply (measureReal_eq_zero_iff).mpr (measure_mono_null _ null)
      intro s ev zero
      exact (not_lt_of_ge (mul_pos rp un).le) (ev.1.trans_eq zero)
    change P.real _≤_
    rw [empty]
    positivity
  · have raw := pr n (k n) nz (j n) (idx n) dl.1 dl.2.1 dl.2.2 budget (ν n) law.1 law.2.1 law.2.2
      a ha (Nat.pos_of_ne_zero az) X Xn |B n*a₀ n| R (h n) coord le_rfl rad e e'
    apply raw.trans
    rw [mul_assoc Y U]
    apply mul_le_mul_of_nonneg_left _ Yp.le
    have first : 2+(2*|C|+1)*X≤U := by dsimp only [U]; linarith only [one_div_pos.mpr lp]
    have second : 1/lo≤U := by dsimp only [U]; linarith only [mul_nonneg (by positivity : 0≤2*|C|+1) Xn]
    have third : 1≤U := by dsimp only [U]; linarith only [one_div_pos.mpr lp,mul_nonneg (by positivity : 0≤2*|C|+1) Xn]
    have t1 := mul_le_mul_of_nonneg_right first (by positivity : 0≤1/R^3)
    have t2 := mul_le_mul_of_nonneg_right second (by positivity : 0≤(1/a₀ n)/R^2)
    have t3 := mul_le_mul_of_nonneg_right third (by positivity : 0≤(1/(d n*a₀ n)^2)/R^4)
    convert add_le_add (add_le_add t1 t2) t3 using 1 <;> ring
end GTAll.Prescribed
