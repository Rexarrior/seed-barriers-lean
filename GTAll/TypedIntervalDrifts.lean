import GTAll.TypedLate
import GTAll.TypedBands
import GTAll.TypedCoefficients
import GTAll.TypedShortfall

namespace GTAll.TypedMargin
open Filter Set Finset MeasureTheory GTAll.Rows GTAll.Prescribed GTAll.ERCenter
set_option autoImplicit false

/-- Uniform deterministic margins for the typed physical response. All
    fixed constants precede the varying population, list and threshold laws. -/
theorem typed_interval_drifts (q β γ C b₀ b₁ k₀ k₁ : ℝ)
    (bp : 0<β) (bq : β<q) (β1 : β≤1) (gp : 0<γ) (g1 : γ≤1)
    (b0 : 0<b₀) (b1 : 0<b₁) (k0 : 0<k₀) (k1 : 0<k₁) :
    ∃ L ε f : ℝ,0<L ∧ 0<ε ∧ 0<f ∧ ∀ᶠ d : ℝ in atTop,
    ∀ (n : ℕ) (_ : 0<n) (degree : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)],
    mean (fun i => (degree i:ℝ))=d → (∀ i,|(degree i:ℝ)-d|≤C*Real.sqrt d) →
    (∀ i,(ν i).real {0}=0) → q≤mean (fun i => (ν i).real {2}) →
    let g := fun i => thresholdCDF (ν i)
    let b := typedB degree d g
    let K := typedK degree d g
    let F := fun z => GTAll.Clocks.vertexResponse degree g z
    let h := fun α z => α+(1-α)*F z-z
    let A := b^2/(2*K)
    Bands b₀ b₁ k₀ k₁ d b K →
    0<b/K ∧ b/K≤L/d^3 ∧
    (∀ α,0≤α → α≤(1-γ/2)*A → h α (b/K)≤ -γ*A/4) ∧
    (∀ α,(1+γ/2)*A≤α → ∀ z∈Set.Icc 0 (L/d^3),γ*A/8≤h α z) ∧
    (∀ z∈Set.Icc (L/d^3) (ε/d),K*z^2/8≤F z-z) ∧
    (∀ z∈Set.Icc (ε/d) β,f≤F z-z) := by
  let L := 1+8*b₁/k₀
  let ε := k₀/128
  have lp : 0<L := by dsimp [L]; positivity
  have ep : 0<ε := by dsimp [ε]; positivity
  obtain ⟨f,fp,late⟩ := late_margin q β ε C bp bq ep
  refine ⟨L,ε,f,lp,ep,fp,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),GTAll.Endpoints.degree_band C,late,
    early_control L b₀ b₁ k₀ k₁ γ lp b0 k0 k1 gp,inverse_small L 3 (by decide) 1 zero_lt_one,
    inverse_small ε 1 (by decide) 1 zero_lt_one] with d d1 band late early small eps
  intro n hn degree ν _ avg envelope positive qmean
  dsimp only
  let g := fun i => thresholdCDF (ν i)
  let b := typedB degree d g
  let K := typedK degree d g
  let A := b^2/(2*K)
  let F := typedResponse degree d g
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have dp : 0<d := by linarith
  have id (z) : GTAll.Clocks.vertexResponse degree g z=F z := (typed_physical_response degree avg g z).symm
  have data (i : Fin n) := atom_data (ν i) (positive i)
  have w (i : Fin n) : 0≤weight degree d i := by dsimp [weight]; positivity
  have range (z : ℝ) (hz : z∈Set.Icc 0 1) : F z∈Set.Icc 0 1 := mix_bound w (weight_sum dp avg)
    (fun i => bin_range hz.1 hz.2 _ (fun j => ((data i).2.2.2.1 j).1) (fun j => ((data i).2.2.2.1 j).2))
  have sm := typed_smooth degree d g 3
  obtain ⟨f0,f1,f2⟩ := typed_jets degree d g (fun i => (data i).1)
  have third (z) (hz : z∈Set.Icc 0 1) : |iteratedDeriv 3 F z|≤64*d^3 := uniform_third degree dp avg
    (fun i => (band.2 _ (envelope i)).2) g (fun i j => by rw [abs_of_nonneg ((data i).2.2.2.1 j).1]; exact ((data i).2.2.2.1 j).2) hz
  change Bands b₀ b₁ k₀ k₁ d b K → _
  intro coeff
  have pk := (mul_pos k0 (sq_pos_of_pos dp)).trans_le coeff.kLow
  have bk := seed_scale coeff dp b0 k0
  have LL : b₁/k₀≤L := by dsimp [L]; nlinarith [div_pos b1 k0,show 8*b₁/k₀=8*(b₁/k₀) by ring]
  have inside := bk.2.2.2.trans (div_le_div_of_nonneg_right LL (pow_pos dp 3).le)
  have localEstimate := early b K coeff F sm f0 f1 f2 third
  refine ⟨bk.2.2.1,inside,?_,?_,?_,?_⟩
  · intro α ap smallA
    have h := localEstimate (b/K) ⟨bk.2.2.1.le,inside⟩
    rw [id]
    exact lower_early pk (range _ ⟨bk.2.2.1.le,inside.trans small.le⟩).1 ap smallA h.2 le_rfl
  · intro α high z hz
    have h := localEstimate z hz
    rw [id]
    exact upper_early pk g1 (range z ⟨hz.1,hz.2.trans small.le⟩).1 h.1 high h.2 le_rfl
  · intro z hz
    rw [id]
    have zz : 0≤z := (div_pos lp (pow_pos dp 3)).le.trans hz.1
    have c (t) (ht : t∈Set.Icc 0 (ε/d)) : iteratedDeriv 2 F t∈Set.Icc (K/2) (3*K/2) := by
      have diff := curvature_lipschitz sm f2 third t ⟨ht.1,ht.2.trans (by simpa using eps.le)⟩
      have tcap := mul_le_mul_of_nonneg_left ((le_div_iff₀ dp).mp ht.2) (sq_nonneg d)
      dsimp [ε] at tcap
      constructor <;> nlinarith only [(abs_le.mp diff).1,(abs_le.mp diff).2,tcap,coeff.kLow]
    apply medium_response sm f0 f1 ⟨zz,hz.2⟩ c
    have start := (div_le_iff₀ (pow_pos dp 3)).mp hz.1
    have bnd := mul_le_mul_of_nonneg_left start k0.le
    have factor : 8*b₁≤k₀*L := by dsimp [L]; field_simp; nlinarith
    have scale := mul_le_mul_of_nonneg_right coeff.kLow (mul_nonneg zz dp.le)
    have step : 8*b*d≤K*z*d := by nlinarith only [(le_div_iff₀ dp).mp coeff.bHigh,bnd,factor,scale]
    exact le_of_mul_le_mul_right step dp
  · intro z hz
    rw [id]
    exact late n hn degree envelope g (fun i => (ν i).real {2})
      (fun i j => ((data i).2.2.2.1 j).1)
      (fun i => ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one⟩)
      (fun i => (data i).2.2.2.2.2) qmean z hz (hz.2.trans β1)

end GTAll.TypedMargin
