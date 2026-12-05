import GTAll.ClockExponents

namespace GTAll.ClockMargins
open Finset Set Filter MeasureTheory GTAll.Clocks
set_option autoImplicit false

/-- Early scales for all terms, expressed in units of e² d⁵/n. -/
theorem early_scales {L ρ n d s r U : ℝ} (lp : 0<L) (rp : 0<ρ) (np : 0<n) (d1 : 1≤d)
    (up : 0≤U) (s0 : 0≤s) (small : s≤L/d^3) (time : r≤U*s) :
    let e := ρ*n/d^3
    let unit := e^2*d^5/n
    n*d^2*s≤L/ρ^2*unit ∧ n*d^4*s^2≤L^2/ρ^2*unit ∧
      n/d^2≤1/ρ^2*unit ∧ 2*d*e≤2/ρ*unit ∧ n*d*r≤U*L/ρ^2*unit := by
  have dp : 0<d := by linarith
  have norm : (ρ*n/d^3)^2*d^5/n=ρ^2*n/d := by field_simp; ring
  dsimp only; rw [norm]
  have sq := pow_le_pow_left₀ s0 small 2
  have p (x : ℝ) (hx : 0≤x) : x/d^2≤x/d := div_le_div_of_nonneg_left hx dp (by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)])
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert mul_le_mul_of_nonneg_left small (by positivity : 0≤n*d^2) using 1; field_simp; ring
  · apply (mul_le_mul_of_nonneg_left sq (by positivity : 0≤n*d^4)).trans
    convert p (n*L^2) (by positivity) using 1 <;> field_simp <;> ring
  · convert p n np.le using 1; field_simp
  · convert p (2*ρ*n) (by positivity) using 1 <;> field_simp <;> ring
  · have bound := time.trans (mul_le_mul_of_nonneg_left small up)
    apply (mul_le_mul_of_nonneg_left bound (by positivity : 0≤n*d)).trans
    convert p (U*L*n) (by positivity) using 1 <;> field_simp <;> ring

/-- On a middle tile the mark probability never exceeds twice the lower
    endpoint, even on the last tile truncated at ε/d. -/
theorem middle_scales {L ρ n d s t r U : ℝ} (lp : 0<L) (rp : 0<ρ) (np : 0<n) (d1 : 1≤d)
    (up : 0≤U) (starts : L/d^3≤s) (t0 : 0≤t) (last : t≤2*s) (time : r≤U*t) :
    let e := ρ*n*d^3*s^2
    let unit := e^2*d^5/n
    n*d^2*t≤2/(ρ^2*L^3)*unit ∧ n*d^4*t^2≤4/(ρ^2*L^2)*unit ∧ n/d^2≤1/(ρ^2*L^4)*unit ∧
      2*d*e≤2/(ρ*L^2)*unit ∧ n*d*r≤(2*U)/(ρ^2*L^3)*unit := by
  have dp : 0<d := by linarith
  have sp := (div_pos lp (pow_pos dp 3)).trans_le starts
  obtain ⟨a,b,c⟩ := middle_denominator np d1 lp rp starts
  let unit := (ρ*n*d^3*s^2)^2*d^5/n
  change n*d^2*s≤unit/(ρ^2*L^3) at a
  change n*d^4*s^2≤unit/(ρ^2*L^2) at b
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left last (by positivity : 0≤n*d^2)
    nlinarith only [h,a,show 2/(ρ^2*L^3)*unit=2*(unit/(ρ^2*L^3)) by ring]
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 last 2) (by positivity : 0≤n*d^4)
    nlinarith only [h,b,show 4/(ρ^2*L^2)*unit=4*(unit/(ρ^2*L^2)) by ring]
  · convert c using 1; ring
  · dsimp only [unit] at b
    convert mul_le_mul_of_nonneg_left b (by positivity : 0≤2*ρ) using 1 <;> (try field_simp) <;> ring
  · have k : d≤d^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)]
    have time' := time.trans (mul_le_mul_of_nonneg_left last up)
    have h := mul_le_mul_of_nonneg_left time' (by positivity : 0≤n*d)
    have g := mul_le_mul_of_nonneg_right k (by positivity : 0≤2*U*n*s)
    have bound := mul_le_mul_of_nonneg_left a (by positivity : 0≤2*U)
    nlinarith only [h,g,bound,show 2*U/(ρ^2*L^3)*unit=2*U*(unit/(ρ^2*L^3)) by ring]

/-- At late times the coarse variance cap already yields stronger exponents. -/
theorem late_scales {ρ n d r U : ℝ} (rp : 0<ρ) (np : 0<n) (d1 : 1≤d)
    (up : 0≤U) (time : r≤U) :
    let e := ρ*n*d
    let unit := e^2*d^5/n
    n*(2*d)^2≤4/ρ^2*unit ∧ n/d^2≤1/ρ^2*unit ∧ 2*d*e≤2/ρ*unit ∧ n*d*r≤U/ρ^2*unit := by
  have dp : 0<d := by linarith
  have norm : (ρ*n*d)^2*d^5/n=ρ^2*n*d^7 := by field_simp; ring
  dsimp only; rw [norm]
  have two := pow_le_pow_right₀ d1 (by decide : 2≤7)
  have one : d≤d^7 := by simpa using pow_le_pow_right₀ d1 (by decide : 1≤7)
  have inv : n/d^2≤n := (div_le_self np.le (one_le_pow₀ d1)).trans le_rfl
  refine ⟨?_,?_,?_,?_⟩
  · convert mul_le_mul_of_nonneg_left two (by positivity : 0≤4*n) using 1 <;> (try field_simp) <;> ring
  · apply inv.trans
    apply (le_mul_of_one_le_right np.le (one_le_pow₀ (n:=7) d1)).trans_eq
    field_simp; ring
  · convert mul_le_mul_of_nonneg_left two (by positivity : 0≤2*ρ*n) using 1 <;> (try field_simp) <;> ring
  · apply (mul_le_mul_of_nonneg_left time (by positivity : 0≤n*d)).trans
    convert mul_le_mul_of_nonneg_left one (by positivity : 0≤n*U) using 1 <;> (try field_simp) <;> ring

end GTAll.ClockMargins
