import GTAll.PrescribedBrownianUnits
import GTAll.PrescribedGaussianDegreeList
namespace GTAll.Prescribed
open Filter Topology Real

/-- A legal exact-size test budget for every population, including zero. -/
noncomputable def brownianTestBudget (n : ℕ) (a x : ℝ) : Fin (n+1) :=
  ⟨min ⌊x*a⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem brownian_rounded_height (a : ℕ → ℝ) (ag : Tendsto a atTop atTop)
    (sparse : Tendsto (fun n : ℕ => a n/n) atTop (𝓝 0)) (x : ℝ) (xp : 0<x) :
    (∀ᶠ n : ℕ in atTop,(brownianTestBudget n (a n) x).val=⌊x*a n⌋₊) ∧
      Tendsto (fun n : ℕ => ((brownianTestBudget n (a n) x).val:ℝ)/a n) atTop (𝓝 x) := by
  have room := sparse.const_mul x
  rw [mul_zero] at room
  have fits : ∀ᶠ n : ℕ in atTop,(brownianTestBudget n (a n) x).val=⌊x*a n⌋₊ := by
    filter_upwards [room.eventually (gt_mem_nhds zero_lt_one),ag.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
      with n small ap nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    rw [←mul_div_assoc] at small
    have fl := (Nat.floor_le (mul_nonneg xp.le ap.le)).trans_lt ((div_lt_iff₀ np).mp small)
    have cap : ⌊x*a n⌋₊≤n := by exact_mod_cast (show (⌊x*a n⌋₊:ℝ)≤n by linarith only [fl])
    exact min_eq_left cap
  refine ⟨fits,?_⟩
  have tiny := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ag
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [fits,ag.eventually_gt_atTop 0,tiny.eventually (gt_mem_nhds ep)] with n eq ap cheap
  rw [Real.dist_eq,eq,abs_lt]
  have top := Nat.floor_le (mul_nonneg xp.le ap.le)
  have low := Nat.lt_floor_add_one (x*a n)
  have p : 1<ε*a n := by simpa only [←one_div] using (div_lt_iff₀ ap).mp (show 1/a n<ε by simpa only [one_div] using cheap)
  constructor
  · exact (lt_sub_iff_add_lt).mpr ((lt_div_iff₀ ap).mpr (by linarith only [low,p]))
  · have le := (div_le_iff₀ ap).mpr top
    linarith only [le,ep]

/-- A monotone physical terminal probability with known lower and upper
bounds at fixed positive heights has the two claimed extreme-budget
limits. All integer comparisons use one common exact-size coupling. -/
theorem brownian_extremes_from_rounded_tests (a₀ : ℕ → ℝ) (grow : Tendsto a₀ atTop atTop)
    (small : Tendsto (fun n : ℕ => a₀ n/n) atTop (𝓝 0)) (P : ∀ n,Fin (n+1) → ℝ)
    (mono : ∀ n,Monotone (P n)) (mass : ∀ n k,0≤P n k ∧ P n k≤1)
    (low high : ℝ → ℝ)
    (nearZero : ∀ ε>0,∃ y>0,high y<ε) (nearOne : ∀ ε>0,∃ y>0,1-ε<low y)
    (tests : ∀ y>0,∀ ε>0,∀ᶠ n : ℕ in atTop,
      low y-ε≤P n (brownianTestBudget n (a₀ n) y) ∧ P n (brownianTestBudget n (a₀ n) y)≤high y+ε)
    (k : ∀ n,Fin (n+1)) :
    (Tendsto (fun n => ((k n).val:ℝ)/a₀ n) atTop (𝓝 0) → Tendsto (fun n => P n (k n)) atTop (𝓝 0)) ∧
    (Tendsto (fun n => ((k n).val:ℝ)/a₀ n) atTop atTop → Tendsto (fun n => P n (k n)) atTop (𝓝 1)) := by
  constructor
  · intro coordinate
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨y,yp,price⟩ := nearZero (ε/2) (half_pos ep)
    have bound := (brownian_rounded_height a₀ grow small y yp).2
    have less := coordinate.eventually_lt bound yp
    filter_upwards [less,grow.eventually_gt_atTop 0,tests y yp (ε/2) (half_pos ep)] with n ord pos paid
    have budgets : k n≤brownianTestBudget n (a₀ n) y := by
      change (k n).val≤_
      exact_mod_cast ((div_lt_div_iff_of_pos_right pos).mp ord).le
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass n _).1]
    linarith only [mono n budgets,paid.2,price]
  · intro coordinate
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨y,yp,price⟩ := nearOne (ε/2) (half_pos ep)
    have bound := (brownian_rounded_height a₀ grow small y yp).2
    filter_upwards [bound.eventually (gt_mem_nhds (lt_add_one y)),coordinate.eventually_ge_atTop (y+1),
      grow.eventually_gt_atTop 0,tests y yp (ε/2) (half_pos ep)] with n rounded actual pos paid
    have budgets : brownianTestBudget n (a₀ n) y≤k n := by
      change (brownianTestBudget n (a₀ n) y).val≤_
      exact_mod_cast ((div_lt_div_iff_of_pos_right pos).mp (rounded.trans_le actual)).le
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (mass n _).2)]
    linarith only [mono n budgets,paid.1,price]
end GTAll.Prescribed
