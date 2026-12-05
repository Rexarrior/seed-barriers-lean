import GTAll.CubicSeedMargins
import GTAll.CubicERRankMean

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ERFixedMargin GTAll.ERCenter GTAll.Rows MeasureTheory
set_option autoImplicit false

theorem all_seed_drifts {c M d T B K L γ n s : ℝ} {F : ℝ → ℝ} (center : Certificate c M T d B K L F s)
    (cp : 0<c) (dp : 0<d) (np : 0<n) (gp : 0<γ) (g1 : γ≤1) (small : M/d≤γ*c/4) (a : ℕ) :
    let h := n*(A B K L/d^3)
    ((a:ℝ)≤(1-γ)*h → drift F (a/n) s≤ -(γ*c/(8*d^3))) ∧
    ((1+γ)*h≤a → ∀ z∈I T d,γ*c/(8*d^3)≤drift F (a/n) z) := by
  let h := n*(A B K L/d^3)
  have hp : 0≤h := mul_nonneg np.le (div_nonneg (cp.le.trans center.A_band.1) (pow_nonneg dp.le 3))
  have cut := reference_rounding hp gp.le g1
  have dr := reference_drifts center cp dp np gp g1 small
  have ss : s∈I T d := ⟨center.peak.interior.1.le,center.peak.interior.2.le⟩
  have adj (z : ℝ) (hz : z∈I T d) (i j : ℕ) (ij : i≤j) : drift F (i/n) z≤drift F (j/n) z := by
    have pos := (center.response z hz).2.2
    have h₁ := div_le_div_of_nonneg_right (show (i:ℝ)≤j by exact_mod_cast ij) np.le
    dsimp [drift]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0≤1-F z by linarith)]
  constructor
  · intro low; exact (adj s ss a _ (cut.2.2.2.2.1 a low)).trans dr.1
  · intro high z hz; exact (dr.2 z hz).trans (adj z hz _ a (cut.2.2.2.2.2 a high))

theorem er_one_mass {d : ℝ} (dp : 0<d) (ν : MeasureTheory.Measure ℕ) [MeasureTheory.IsProbabilityMeasure ν]
    (positive : ν.real {0}=0)
    (band : 0≤d*(1-deriv (fun z => GTAll.ERCenter.response (GTAll.ERCenter.thresholdCDF ν) (d*z)) 0)) :
    GTAll.ERCenter.thresholdCDF ν 0=0 ∧ GTAll.ERCenter.thresholdCDF ν 1≤1/d := by
  let g := thresholdCDF ν
  have hg (j : ℕ) : |g j|≤1 := by
    have non : 0≤g j := measureReal_nonneg
    rw [abs_of_nonneg non]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.measureReal_univ_eq_one
  have z : g 0=0 := by simpa [g,GTAll.ERCenter.thresholdCDF,show Set.Iic (0:ℕ)={0} by ext k; simp] using positive
  have h := GTAll.ERCenter.response_jet_zero hg d 1
  simp only [iteratedDeriv_one,pow_one,Function.iterate_one,GTAll.Rows.delta,z,sub_zero] at h
  change 0≤d*(1-deriv (fun x => GTAll.ERCenter.response g (d*x)) 0) at band
  rw [h] at band
  exact ⟨z,(le_div_iff₀ dp).mpr (by nlinarith only [(mul_nonneg_iff_of_pos_left dp).mp band])⟩
end GTAll.CubicPassage
