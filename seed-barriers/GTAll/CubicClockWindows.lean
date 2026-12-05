import GTAll.ClockWindows

namespace GTAll.CubicPassage
open Finset Set GTAll.Clocks GTAll.ClockMargins
set_option autoImplicit false

noncomputable def cubicTileError (q : Zone) (ρ n d s : ℝ) : ℝ := match q with
  | .early => ρ*n/d^2
  | .middle => ρ*n*d^4*s^3
  | .late => ρ*n*d

structure CubicTile (q : Zone) (L β n d s u r : ℝ) : Prop where
  left : 0≤u
  ordered : u≤r
  horizon : r≤clockTime β
  shape : match q with
    | .early => u=0 ∧ hitProb r≤L/d^2
    | .middle => L/d^2≤s ∧ hitProb r≤2*s
    | .late => True

theorem cubic_log_cost {L d β : ℝ} (lp : 0<L) (dp : 1≤d) (bp : 0<β)
    (first : L/d^2≤β) :
    (⌊Real.log (β/(L/d^2))/Real.log 2⌋₊+1:ℕ)≤
       (1+|Real.log (β/L)|/Real.log 2+2/Real.log 2)*(1+Real.log d) := by
  have d0 : 0<d := by linarith
  have s0 : 0<L/d^2 := by positivity
  have q0 : 0≤Real.log (β/(L/d^2)) := Real.log_nonneg ((one_le_div s0).mpr first)
  have lg : 0<Real.log 2 := Real.log_pos (by norm_num)
  have floor := Nat.floor_le (div_nonneg q0 lg.le)
  have id : Real.log (β/(L/d^2))=Real.log (β/L)+2*Real.log d := by
    rw [show β/(L/d^2)=β/L*d^2 by field_simp,Real.log_mul (div_ne_zero bp.ne' lp.ne') (pow_ne_zero 2 d0.ne'),Real.log_pow]; norm_num
  have norm : 0≤Real.log d := Real.log_nonneg dp
  rw [id] at floor
  push_cast
  rw [id]
  have a := div_le_div_of_nonneg_right (le_abs_self (Real.log (β/L))) lg.le
  have b := div_nonneg (abs_nonneg (Real.log (β/L))) lg.le
  have c := div_nonneg (by norm_num : (0:ℝ)≤2) lg.le
  nlinarith only [floor,a,b,c,mul_nonneg b norm,norm,
    show (Real.log (β/L)+2*Real.log d)/Real.log 2=Real.log (β/L)/Real.log 2+(2/Real.log 2)*Real.log d by ring]


theorem cubic_window_tile {L β d ε n : ℝ} (lp : 0<L) (dp : 0<d) (ep : 0<ε)
    (xb : L/d^2≤ε/d) (bb : ε/d≤β) (b1 : β<1) :
    let x := L/d^2
    let b := ε/d
    (let w := startWindow x; CubicTile w.zone L β n d w.base w.left w.right) ∧
    (let w := lastWindow b β; CubicTile w.zone L β n d w.base w.left w.right) ∧
    ∀ j,let w := middleWindow x b j; CubicTile w.zone L β n d w.base w.left w.right := by
  let x := L/d^2
  let b := ε/d
  have xp : 0<x := by dsimp [x]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have start := clock_inverse xp.le (xb.trans bb) b1
  have endpt := clock_inverse bp.le bb b1
  have mo := clock_mono bb b1
  dsimp only; refine ⟨⟨le_rfl,start.1,clock_mono (xb.trans bb) b1,rfl,start.2.1.le⟩,⟨endpt.1,mo,le_rfl,True.intro⟩,?_⟩
  intro j
  let s := x*2^j
  have sp : 0<s := by dsimp [s]; positivity
  have lo : 0≤min s b := le_min sp.le bp.le
  have hi : 0≤min (2*s) b := le_min (by positivity) bp.le
  have last : min (2*s) b≤β := (min_le_right _ _).trans bb
  have low := clock_inverse lo ((min_le_right _ _).trans bb) b1
  have high := clock_inverse hi last b1
  have order := clock_mono (min_le_min_right b (by linarith : s≤2*s)) (last.trans_lt b1)
  refine ⟨low.1,order,clock_mono last b1,?_,high.2.1.le.trans (min_le_left _ _)⟩
  exact le_mul_of_one_le_right xp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))


end GTAll.CubicPassage
