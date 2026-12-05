import GTAll.TypedCoefficients
namespace GTAll.TypedMargin
open Finset MeasureTheory Set
open Classical

/-- The concrete threshold law in the equal-marginals examples. -/
noncomputable def thresholdThreeAtoms (p q : ℝ) : Measure ℕ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal q • Measure.dirac 2 +
    ENNReal.ofReal (1-p-q) • Measure.dirac 3

theorem threshold_three_atoms_probability {p q : ℝ} (pn : 0≤p) (qn : 0≤q) (room : p+q≤1) :
    IsProbabilityMeasure (thresholdThreeAtoms p q) := by
  have rn : 0≤1-p-q := by linarith only [room]
  constructor
  simp only [thresholdThreeAtoms,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,
    mem_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add pn qn,←ENNReal.ofReal_add (add_nonneg pn qn) rn,
    show p+q+(1-p-q)=1 by ring,ENNReal.ofReal_one]

theorem threshold_three_atoms_masses {p q : ℝ} (pn : 0≤p) (qn : 0≤q) (room : p+q≤1) :
    (thresholdThreeAtoms p q).real {0}=0 ∧ (thresholdThreeAtoms p q).real {1}=p ∧
    (thresholdThreeAtoms p q).real {2}=q ∧ (thresholdThreeAtoms p q).real {3}=1-p-q := by
  have rn : 0≤1-p-q := by linarith only [room]
  norm_num [thresholdThreeAtoms,Measure.real,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
    Set.indicator_apply,ENNReal.toReal_ofReal pn,ENNReal.toReal_ofReal qn,ENNReal.toReal_ofReal rn]

/-- A fair choice between the high and low degree classes has exactly
the same marginal threshold law after interchanging the assignments. -/
theorem swap_degree_classes_preserves_threshold_marginal (p q t : ℝ) :
    (2:ENNReal)⁻¹ • thresholdThreeAtoms (p+t) q + (2:ENNReal)⁻¹ • thresholdThreeAtoms (p-t) q =
    (2:ENNReal)⁻¹ • thresholdThreeAtoms (p-t) q + (2:ENNReal)⁻¹ • thresholdThreeAtoms (p+t) q := add_comm _ _

theorem threshold_marginal_for_equal_classes {p q t : ℝ} (lo : 0≤p-t) (hi : 0≤p+t) (qn : 0≤q)
    (room₁ : p+t+q≤1) (room₂ : p-t+q≤1) :
    (2:ENNReal)⁻¹ • thresholdThreeAtoms (p+t) q + (2:ENNReal)⁻¹ • thresholdThreeAtoms (p-t) q =
      thresholdThreeAtoms p q := by
  have r₁ : 0≤1-(p+t)-q := by linarith only [room₁]
  have r₂ : 0≤1-(p-t)-q := by linarith only [room₂]
  have half (v w : ℝ) (hv : 0≤v) (hw : 0≤w) :
      (2:ENNReal)⁻¹*ENNReal.ofReal v+(2:ENNReal)⁻¹*ENNReal.ofReal w=ENNReal.ofReal ((v+w)/2) := by
    rw [←mul_add,←ENNReal.ofReal_add hv hw,div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)⁻¹)]
    simp only [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat]
  unfold thresholdThreeAtoms
  simp only [smul_add,smul_smul,smul_eq_mul]
  have collect {a b c d e f : Measure ℕ} : a+b+c+(d+e+f)=(a+d)+(b+e)+(c+f) := by abel
  rw [collect,←add_smul,←add_smul,←add_smul,half _ _ hi lo,half _ _ qn qn,half _ _ r₁ r₂]
  rw [show (p+t+(p-t))/2=p by ring,show (q+q)/2=q by ring,show (1-(p+t)-q+(1-(p-t)-q))/2=1-p-q by ring]
end GTAll.TypedMargin
