import GTAll.PrescribedWindowOrdinaryOscillation
import GTAll.ClockTileTimes

namespace GTAll.Clocks
open MeasureTheory Set Filter Topology GTAll.ClockMargins

/-- Two-sided fluctuation at an arbitrary scaled center. The time interval
is clipped by both physical endpoints, even if the center is an endpoint.
The bound is uniform in the deterministic seed identities. -/
theorem physical_window_oscillation {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n)) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {d t m δ e : ℝ} (np : 0<n) (dp : 0<d) (tp : 0<t)
    (small : 16*t≤1/2) (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1)
    (mid : m∈Icc 0 16) (rad : 0≤δ) (ep : 0<e) :
    let σ := d*Real.sqrt (n*t)
    let H (s : ℝ) w := ordinaryField j S ν (clockTime (s*t)) w/σ
    (Measure.pi (fun i => clockRowLaw (j i) ν)).real
      {w | ∃ s∈Icc 0 16,|s-m|≤δ ∧ e≤|H s w-H m w|} ≤ 2048*δ/e^2 := by
  intro σ H
  let a := max 0 (m-δ)
  let b := min 16 (m+δ)
  have am : a≤m := max_le mid.1 (by linarith)
  have mb : m≤b := le_min mid.2 (by linarith)
  have b16 : b≤16 := min_le_left _ _
  have scale : (0:ℝ)<n*t := mul_pos (by exact_mod_cast np) tp
  have sp : 0<σ := mul_pos dp (Real.sqrt_pos.mpr scale)
  have σsq : σ^2=d^2*(n*t) := by rw [show σ=d*Real.sqrt (n*t) from rfl,mul_pow,Real.sq_sqrt scale.le]
  let U (s : ℝ) := clockTime (s*t)
  have Lips := early_clock_increment (mul_le_mul_of_nonneg_right (am.trans mb) tp.le)
    ((mul_le_mul_of_nonneg_right b16 tp.le).trans small)
  have width : U b-U a≤4*δ*t := by
    have r : b-a≤2*δ := by linarith only [min_le_right (16:ℝ) (m+δ),le_max_right (0:ℝ) (m-δ)]
    linarith only [Lips,mul_le_mul_of_nonneg_right r tp.le]
  have mono {x y : ℝ} (xy : x≤y) (y16 : y≤16) : U x≤U y :=
    clock_mono (mul_le_mul_of_nonneg_right xy tp.le)
      (lt_of_le_of_lt ((mul_le_mul_of_nonneg_right y16 tp.le).trans small) (by norm_num))
  have ua : 0≤U a := (clock_inverse (mul_nonneg (le_max_left _ _) tp.le)
    ((mul_le_mul_of_nonneg_right ((am.trans mb).trans b16) tp.le).trans small) (by norm_num)).1
  have osc := physical_ordinary_oscillation j S ν cap thin ua
    (show U m∈Icc (U a) (U b) from ⟨mono am mid.2,mono mb b16⟩) (mul_pos ep sp)
  apply le_trans (measureReal_mono (μ:=Measure.pi (fun i => clockRowLaw (j i) ν)) ?_) (osc.trans ?_)
  · rintro w ⟨s,hs,near,large⟩
    have side := abs_le.mp near
    have as' : a≤s := max_le hs.1 (by linarith only [side.1])
    have sb : s≤b := le_min hs.2 (by linarith only [side.2])
    refine ⟨U s,⟨mono as' hs.2,mono sb b16⟩,?_⟩
    change e≤|ordinaryField j S ν (U s) w/σ-ordinaryField j S ν (U m) w/σ| at large
    rwa [←sub_div,abs_div,abs_of_pos sp,le_div_iff₀ sp] at large
  · rw [mul_pow,σsq]
    calc 512*n*d^2*(U b-U a)/(e^2*(d^2*(n*t))) ≤ 512*n*d^2*(4*δ*t)/(e^2*(d^2*(n*t))) := by gcongr
         _ = _ := by field_simp [ep.ne',dp.ne',tp.ne',show (n:ℝ)≠0 by exact_mod_cast np.ne']; ring

/-- Oscillations of the actual leading field vanish for every shrinking
neighborhood and every sequence of genuine centers inside the early interval. -/
theorem shrinking_physical_window (j : ∀ n,Fin n → ℕ) (S : ∀ n,Finset (Fin n)) (ν : ℕ → Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] {d t m δ : ℕ → ℝ}
    (range : ∀ᶠ n in atTop,0<d n ∧ 0<t n ∧ 16*t n≤1/2 ∧ (∀ i,(j n i:ℝ)≤2*d n) ∧
      (ν n).real {1}*d n≤1 ∧ m n∈Icc 0 16 ∧ 0≤δ n)
    (shrink : Tendsto δ atTop (𝓝 0)) (e : ℝ) (ep : 0<e) :
    let H (n : ℕ) (s : ℝ) w := ordinaryField (j n) (S n) (ν n) (clockTime (s*t n)) w/(d n*Real.sqrt (n*t n))
    Tendsto (fun n => (Measure.pi (fun i => clockRowLaw (j n i) (ν n))).real
      {w | ∃ s∈Icc 0 16,|s-m n|≤δ n ∧ e≤|H n s w-H n (m n) w|}) atTop (𝓝 0) := by
  intro H
  have cost := (shrink.const_mul 2048).div_const (e^2)
  rw [mul_zero,zero_div] at cost
  apply squeeze_zero' (.of_forall fun n => measureReal_nonneg) _ cost
  filter_upwards [range,eventually_gt_atTop (0:ℕ)] with n h np
  obtain ⟨dp,tp,small,cap,thin,mid,rad⟩ := h
  exact physical_window_oscillation (j n) (S n) (ν n) np dp tp small cap thin mid rad ep

end GTAll.Clocks
