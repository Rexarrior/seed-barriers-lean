import GTAll.DyadicEvents
import GTAll.ClockEndpoints
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace GTAll.ClockMargins
open Finset Set Filter GTAll.ERFixedMargin GTAll.Clocks
set_option autoImplicit false

noncomputable def clockTime (z : ℝ) := -Real.log (1-z)

theorem clock_inverse {z β : ℝ} (z0 : 0≤z) (zb : z≤β) (b1 : β<1) :
    0≤clockTime z ∧ hitProb (clockTime z)=z ∧ clockTime z≤z/(1-β) := by
  have z1 := zb.trans_lt b1
  have zp : 0<1-z := sub_pos.mpr z1
  have bp : 0<1-β := sub_pos.mpr b1
  have log := Real.one_sub_inv_le_log_of_pos zp
  have lt : -Real.log (1-z)≤z/(1-z) := by
    have eq : z/(1-z)=(1-z)⁻¹-1 := by field_simp
    rw [eq]; linarith
  refine ⟨neg_nonneg.mpr (Real.log_nonpos zp.le (by linarith)),?_,
    lt.trans (div_le_div_of_nonneg_left z0 bp (by linarith))⟩
  unfold hitProb clockTime; rw [neg_neg,Real.exp_log zp]; ring

theorem clock_mono {a b : ℝ} (ab : a≤b) (b1 : b<1) : clockTime a≤clockTime b :=
  neg_le_neg (Real.log_le_log (sub_pos.mpr b1) (sub_le_sub_left ab 1))

theorem clock_time_hit {u : ℝ} (up : 0≤u) :
    hitProb u∈Set.Ico 0 1 ∧ clockTime (hitProb u)=u := by
  have c := Real.exp_le_one_iff.mpr (neg_nonpos.mpr up)
  constructor
  · unfold hitProb; constructor <;> linarith [Real.exp_pos (-u)]
  · simp [hitProb,clockTime]

/-- An explicit finite size for the middle dyadic union under the manuscript
    scaling; the number only grows logarithmically with the degree. -/
theorem dyadic_rank_cap {s β : ℝ} (sp : 0<s) :
    let J := ⌊Real.log (β/s)/Real.log 2⌋₊+1
    ∀ y∈Set.Icc s β, ∃ j<J, s*2^j≤y ∧ y<s*2^(j+1) := by
  obtain ⟨J,cover⟩ := finite_doubling (β:=β) sp
  dsimp only
  intro y hy
  obtain ⟨j,_,lo,hi⟩ := cover y hy
  have p : (2:ℝ)^j≤β/s := (le_div_iff₀ sp).mpr (by simpa [mul_comm] using lo.trans hy.2)
  have q := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) p
  rw [Real.log_pow] at q
  have bound : j≤⌊Real.log (β/s)/Real.log 2⌋₊ :=
    Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr q)
  exact ⟨j,Nat.lt_succ_of_le bound,lo,hi⟩

theorem dyadic_log_cost {L d β : ℝ} (lp : 0<L) (dp : 1≤d) (bp : 0<β)
    (first : L/d^3≤β) :
    (⌊Real.log (β/(L/d^3))/Real.log 2⌋₊+1:ℕ)≤
       (1+|Real.log (β/L)|/Real.log 2+3/Real.log 2)*(1+Real.log d) := by
  have d0 : 0<d := by linarith
  have s0 : 0<L/d^3 := by positivity
  have q0 : 0≤Real.log (β/(L/d^3)) := Real.log_nonneg ((one_le_div s0).mpr first)
  have lg : 0<Real.log 2 := Real.log_pos (by norm_num)
  have floor := Nat.floor_le (div_nonneg q0 lg.le)
  have id : Real.log (β/(L/d^3))=Real.log (β/L)+3*Real.log d := by
    rw [show β/(L/d^3)=β/L*d^3 by field_simp,Real.log_mul (div_ne_zero bp.ne' lp.ne') (pow_ne_zero 3 d0.ne'),Real.log_pow]; norm_num
  have norm : 0≤Real.log d := Real.log_nonneg dp
  rw [id] at floor
  push_cast
  rw [id]
  have a := div_le_div_of_nonneg_right (le_abs_self (Real.log (β/L))) lg.le
  have b := div_nonneg (abs_nonneg (Real.log (β/L))) lg.le
  have c := div_nonneg (by norm_num : (0:ℝ)≤3) lg.le
  nlinarith only [floor,a,b,c,mul_nonneg b norm,norm,
    show (Real.log (β/L)+3*Real.log d)/Real.log 2=Real.log (β/L)/Real.log 2+(3/Real.log 2)*Real.log d by ring]

end GTAll.ClockMargins
