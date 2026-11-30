import GTAll.CubicSeedMargins
import GTAll.CubicERTiles
import GTAll.FixedSeedsER

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ERFixedMargin GTAll.ERCenter GTAll.Rows GTAll.Marks GTAll.HitTimes Finset MeasureTheory
set_option autoImplicit false

/-- Compare the original expected queue to the Poisson drift at every
    integer rank, with the exact manuscript coupling error d² k/n. -/
theorem er_rank_mean {n : ℕ} [Nonempty (Fin n)] (S : Finset (Fin n)) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d : ℝ} (dp : 0<d) (rate : μ.real {true}=d/n) (k : ℕ) :
    let F := fun z => GTAll.ERCenter.response (thresholdCDF ν) (d*z)
    |meanLine S ν μ k-n*drift F ((S.card:ℝ)/n) ((k:ℝ)/n)|≤d^2*((k:ℝ)/n) := by
  have np : 0<(n:ℝ) := by exact_mod_cast (Fintype.card_fin n ▸ Fintype.card_pos (α:=Fin n))
  let g := thresholdCDF ν
  have hg (j : ℕ) : g j∈Set.Icc 0 1 := ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one⟩
  have p1 : d/n≤1 := rate ▸ (measureReal_mono (μ:=μ) (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have bound := binomial_poisson (div_nonneg dp.le np.le) p1 k g hg
  have b (j) : erParameter ν μ j=bin (d/n) j g := by
    rw [←rate,←threshold_crossing_real]; exact congrArg ENNReal.toReal (threshold_binomial_parameter j ν μ).symm
  have ss : (S.card:ℝ)≤n := by exact_mod_cast ((card_le_univ S).trans_eq (Fintype.card_fin n))
  have x : d*((k:ℝ)/n)=k*(d/n) := by ring
  have id : meanLine S ν μ k-n*drift (fun z => GTAll.ERCenter.response g (d*z)) ((S.card:ℝ)/n) ((k:ℝ)/n)=
      (n-S.card:ℝ)*(bin (d/n) k g-GTAll.ERCenter.response g (k*(d/n))) := by
    simp only [meanLine,drift,Fintype.card_fin,b,x]; field_simp; ring
  dsimp only; rw [id,abs_mul,abs_of_nonneg (sub_nonneg.mpr ss)]
  convert mul_le_mul (sub_le_self _ (Nat.cast_nonneg (α:=ℝ) S.card)) bound (abs_nonneg _) np.le using 1
  field_simp; ring

/-- Rounding the negative witness down loses strictly less than one vertex:
    this uses response monotonicity even at a boundary. -/
theorem rounded_low {T d n s a u : ℝ} {F : ℝ → ℝ} (data : MonotoneOn F (I T d)) (np : 0<n)
    (ss : s∈I T d) (a1 : a≤1) (neg : drift F a s≤ -u) :
    let k := ⌊n*s⌋₊
    (k:ℝ)/n∈I T d ∧ n*drift F a ((k:ℝ)/n)< -n*u+1 := by
  let k := ⌊n*s⌋₊
  have cap : (k:ℝ)≤n*s := Nat.floor_le (mul_nonneg np.le ss.1)
  have touch : n*s-1<(k:ℝ) := Nat.sub_one_lt_floor _
  have lower : (k:ℝ)/n≤s := (div_le_iff₀ np).mpr (by linarith only [cap,mul_comm n s])
  have member : (k:ℝ)/n∈I T d := ⟨div_nonneg (Nat.cast_nonneg _) np.le,lower.trans ss.2⟩
  refine ⟨member,?_⟩
  have h := mul_le_mul_of_nonneg_left (data member ss lower) (sub_nonneg.mpr a1)
  have below : n*(drift F a (k/n)+k/n)≤n*(drift F a s+s) := by
    apply mul_le_mul_of_nonneg_left _ np.le; dsimp [drift]; linarith only [h]
  have kId : n*((k:ℝ)/n)=k := by field_simp
  nlinarith only [below,touch,mul_le_mul_of_nonneg_left neg np.le,kId]

/-- The exact coupling error is absorbed throughout a cubic middle tile. -/
theorem middle_rank_error {d n y T a : ℝ} (dp : 0<d) (np : 0<n) (tp : 0<T) (ap : 0<a)
    (lower : T/d^2≤y) (size : d^3≤a*n*T^2) : d^2*y≤a*n*d^3*y^3 := by
  have cross := (div_le_iff₀ (pow_pos dp 2)).mp lower
  have y0 := (div_pos tp (pow_pos dp 2)).le.trans lower
  have pow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le cross 2) (mul_nonneg ap.le np.le)
  have b : 1≤a*n*d*y^2 := by
    apply le_of_mul_le_mul_right (a:=d^3) _ (pow_pos dp 3)
    nlinarith only [pow,size]
  nlinarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (sq_nonneg d) y0)]
end GTAll.CubicPassage
