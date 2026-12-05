import GTAll.CubicThreeIntervals
import GTAll.CubicERLower
import GTAll.ERLevelEndpoint

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ERFixedMargin GTAll.ERCenter GTAll.Rows GTAll.Marks GTAll.HitTimes GTAll.Endpoints Finset MeasureTheory
set_option autoImplicit false

theorem er_upper_cubic {n : ℕ} [Nonempty (Fin n)] (S : Finset (Fin n)) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d T γ c M B K L s ε β f m : ℝ}
    (d1 : 1≤d) (tp : 0<T) (cp : 0<c) (gp : 0<γ) (g1 : γ≤1) (bp : 0≤β) (fp : 0<f) (mp : 0<m)
    (rate : μ.real {true}=d/n) (q0 : thresholdCDF ν 0=0) (q1 : thresholdCDF ν 1≤1/d)
    (center : Certificate c M T d B K L (fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)) s)
    (small : M/d≤γ*c/4) (size : T<(γ*c/16)*n/d^3) (middleSize : d^3≤(m/2)*n*T^2)
    (mid : ∀ z∈Set.Icc (T/d^2) (ε/d),m*d^3*z^3≤GTAll.ERCenter.response (thresholdCDF ν) (d*z)-z)
    (late : ∀ k : ℕ,(k:ℝ)/n∈Set.Icc (ε/d) β → f≤bin (d/n) k (thresholdCDF ν)-k/n)
    (high : (1+γ)*(n*(A B K L/d^3))≤S.card) :
    let r := γ*c/16
    let ρ := m/4
    let t := ⌊β*n⌋₊
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {w | let T := ((closure (graph w.2.1) w.1 S).card:ℝ)
      (n:ℝ)-T>n*endpointMiss t ν μ+(n:ℝ)^(2/3:ℝ) ∨
        T<n*(ν.real {3}*(binomLaw (Fin t) μ).real (Set.Ici 3))-(n:ℝ)^(2/3:ℝ)}≤
      (16*(T+T^2/2)/r^2+32/ρ^2*((32/31)/T^5+(16/15)/T^4)+32/f^2)*d^4/n+2*Real.exp (-2*(n:ℝ)^(1/3:ℝ)) := by
  let F := fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)
  let r := γ*c/16
  let ρ := m/4
  have rp : 0<r := by dsimp [r]; positivity
  have pp : 0<ρ := by dsimp [ρ]; positivity
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  have dp : 0<d := by linarith
  have p1 : d/n≤1 := rate ▸ (measureReal_mono (μ:=μ) (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have hg (j : ℕ) : thresholdCDF ν j∈Set.Icc 0 1 := ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one⟩
  have early (k : ℕ) (cut : k≤⌊(n:ℝ)*(T/d^2)⌋₊) : r*n/d^3<meanLine S ν μ k := by
    have y : (k:ℝ)/n∈I T d := ⟨div_nonneg (Nat.cast_nonneg _) np.le,(div_le_iff₀ np).mpr (by
      have h := (show (k:ℝ)≤(⌊(n:ℝ)*(T/d^2)⌋₊:ℕ) by exact_mod_cast cut).trans (Nat.floor_le (by positivity))
      linarith only [h,mul_comm (n:ℝ) (T/d^2)])⟩
    have a := mul_le_mul_of_nonneg_left ((all_seed_drifts center cp dp np gp g1 small S.card).2 high _ y) np.le
    have b := (abs_le.mp (er_rank_mean S ν μ dp rate k)).1
    have cc := (le_div_iff₀ (pow_pos dp 2)).mp y.2
    have eq : (n:ℝ)*(γ*c/(8*d^3))=2*(r*n/d^3) := by dsimp [r]; ring
    rw [eq] at a
    linarith only [a,b,cc,size,mul_comm (d^2) ((k:ℝ)/n)]
  have middle (k : ℕ) (lo : T/d^2≤(k:ℝ)/n) (hi : (k:ℝ)/n≤ε/d) : ρ*n*d^3*((k:ℝ)/n)^3<meanLine S ν μ k := by
    let y := (k:ℝ)/n
    have yp : 0<y := (div_pos tp (pow_pos dp 2)).trans_le lo
    have compare := (abs_le.mp (er_rank_mean S ν μ dp rate k)).1
    have yr : (n:ℝ)*y=k := by dsimp [y]; field_simp
    have penalty := middle_rank_error dp np tp (half_pos mp) lo middleSize
    have response := GTAll.ERCenter.response_range (fun j => (hg j).1) (fun j => (hg j).2) (mul_nonneg dp.le yp.le)
    have lift : F y-y≤drift F ((S.card:ℝ)/n) y := by
      dsimp only [drift]; nlinarith only [mul_nonneg (div_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) np.le) (sub_nonneg.mpr response.2)]
    have raw := mul_le_mul_of_nonneg_left ((mid y ⟨lo,hi⟩).trans lift) np.le
    have eps := mul_pos (mul_pos (mul_pos pp np) (pow_pos dp 3)) (pow_pos yp 3)
    change -_≤meanLine S ν μ k-n*drift F ((S.card:ℝ)/n) y at compare
    change d^2*y≤_ at penalty
    dsimp [ρ] at eps ⊢
    nlinarith only [compare,raw,penalty,eps]
  have last (k : ℕ) (lo : ε/d≤(k:ℝ)/n) (hi : (k:ℝ)/n≤β) : f*n/2<meanLine S ν μ k := by
    let g := thresholdCDF ν
    have eq : erParameter ν μ k=bin (d/n) k g := by
      rw [←rate,←threshold_crossing_real]; exact congrArg ENNReal.toReal (threshold_binomial_parameter k ν μ).symm
    have bin1 := (GTAll.Prescribed.bin_range (div_nonneg dp.le np.le) p1 k (fun i => (hg i).1) (fun i => (hg i).2)).2
    have rank : (n:ℝ)*((k:ℝ)/n)=k := by field_simp
    simp only [meanLine,Fintype.card_fin,eq]
    nlinarith only [mul_le_mul_of_nonneg_left (late k ⟨lo,hi⟩) np.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (sub_nonneg.mpr bin1),rank,mul_pos fp np]
  have pass := cubic_three_intervals (m:=n) S ν μ d1 tp rp pp fp bp q0 q1 (by simpa using rate)
    (by simpa only [Fintype.card_fin] using early) (by simpa only [Fintype.card_fin] using middle) (by simpa only [Fintype.card_fin] using last)
  have term := er_level_transfer (n:=n) (by simp) S ⌊β*n⌋₊ 3 ν μ (Real.rpow_pos_of_pos np (2/3))
  simp only [Fintype.card_fin] at term pass
  rw [endpoint_exponent np] at term
  exact term.trans (add_le_add_right pass _)
end GTAll.CubicPassage
