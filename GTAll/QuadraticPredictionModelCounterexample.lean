import GTAll.TypedThreeAtomPopulation
import GTAll.CubicModelJets
import GTAll.AllThresholdDerivativeAtoms
namespace GTAll.CubicPassage
open Set MeasureTheory Finset GTAll.TypedMargin GTAll.Rows GTAll.ERCenter GTAll.CubicFold

noncomputable def counterFirst (d : ℝ) := (1-1/d)/d
noncomputable def counterThreshold (d : ℝ) := thresholdThreeAtoms (counterFirst d) (counterFirst d+1/d)
noncomputable def counterResponse (d : ℝ) (z : ℝ) := GTAll.ERCenter.response (thresholdCDF (counterThreshold d)) (d*z)
noncomputable def counterThird (d : ℝ) := 1-3*counterFirst d-3/d

theorem quadratic_sign_counterexample_data {d : ℝ} (hd : 16≤d) :
    IsProbabilityMeasure (counterThreshold d) ∧
    1-deriv (counterResponse d) 0=1/d ∧ iteratedDeriv 2 (counterResponse d) 0=d ∧
    counterThird d∈Icc (1/2:ℝ) 1 ∧ Data 10 d 1 1 (counterThird d) 16 (counterResponse d) := by
  let p := counterFirst d
  let q := p+1/d
  have dp : 0<d := by linarith only [hd]
  have inv : 0≤1/d := by positivity
  have cap : 1/d≤1/16 := (div_le_div_iff₀ dp (by norm_num : (0:ℝ)<16)).mpr (by linarith only [hd])
  have pn : 0≤p := div_nonneg (by linarith only [cap]) dp.le
  have pc : p≤1/d := div_le_div_of_nonneg_right (by linarith only [inv]) dp.le
  have qn : 0≤q := add_nonneg pn inv
  have room : p+q≤1 := by dsimp only [q];linarith only [pc,cap]
  let ν := counterThreshold d
  letI : IsProbabilityMeasure ν := threshold_three_atoms_probability pn qn room
  have masses := threshold_three_atoms_masses pn qn room
  change ν.real {0}=0 ∧ ν.real {1}=p ∧ ν.real {2}=q ∧ ν.real {3}=1-p-q at masses
  have jets (j : ℕ) := (full_response_derivative_atoms (fun _ : Unit => 1) d ν j).2.1
  have one := jets 0
  have two := jets 1
  have three := jets 2
  norm_num [sum_range_succ,Nat.choose,iteratedDeriv_one,masses.2.1,masses.2.2.1,masses.2.2.2] at one two three
  have slope : 1-deriv (counterResponse d) 0=1/d := by
    change 1-deriv (fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)) 0=_
    rw [one];dsimp [p,counterFirst];field_simp [dp.ne'];ring
  have curvature : iteratedDeriv 2 (counterResponse d) 0=d := by
    change iteratedDeriv 2 (fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)) 0=_
    rw [two];dsimp [q];field_simp;ring
  have thirdJet : iteratedDeriv 3 (counterResponse d) 0/d^3=counterThird d := by
    change iteratedDeriv 3 (fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)) 0/d^3=_
    rw [three];change _=1-3*p-3/d;dsimp [q];field_simp;ring
  have band : counterThird d∈Icc (1/2:ℝ) 1 := by
    change 1/2≤1-3*p-3/d ∧ 1-3*p-3/d≤1
    rw [show 3/d=3*(1/d) by ring]
    constructor <;> linarith only [cap,pc,pn,inv]
  refine ⟨inferInstance,slope,curvature,band,?_⟩
  have g0 : thresholdCDF ν 0=0 := by
    simpa [thresholdCDF,show Set.Iic (0:ℕ)=({0}:Set ℕ) by ext k;simp] using masses.1
  have data := poisson_fold_data (T:=10) (by norm_num) dp (thresholdCDF ν)
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) g0
    (fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h))
  change Data 10 d (d*(1-deriv (counterResponse d) 0)) (iteratedDeriv 2 (counterResponse d) 0/d)
    (iteratedDeriv 3 (counterResponse d) 0/d^3) 16 (counterResponse d) at data
  simpa [slope,curvature,thirdJet,dp.ne'] using data
end GTAll.CubicPassage
