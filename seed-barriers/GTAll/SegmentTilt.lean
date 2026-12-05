import GTAll.OptionalWealth
import GTAll.StoppingBounds
import GTAll.TiltBoundary

namespace GTAll.Clocks

open MeasureTheory intervalIntegral Set GTAll.ClockQueue

noncomputable def physicalTilt (θ sign : ℝ) (s : ℝ) := -2*sign*θ*Real.exp (2*s)
noncomputable def budgetRate (θ B M : ℝ) := θ^2*B^2*M/(2*(1-θ*B/3))

/-- A segment of rate w contributes at most K h in compensating cumulant.
    The integrated linear part is exactly the continuous drift of e^{2t}W. -/
theorem segment_compensator {s h r M w θ sign : ℝ} (hh : 0≤h) (hr : s+h≤r)
    (hw : w∈Icc 0 M) (t0 : 0≤θ) (hsign : |sign|=1) (small : θ*(2*Real.exp (2*r))<3) :
    let f := physicalTilt θ sign
    let B := 2*Real.exp (2*r)
    w*(tiltPrimitive f (s+h)-tiltPrimitive f s)≤
      -sign*θ*w*(Real.exp (2*(s+h))-Real.exp (2*s))+budgetRate θ B M*h := by
  let f := physicalTilt θ sign
  let X := fun v : ℝ => -2*sign*Real.exp (2*(s+v))
  let B := 2*Real.exp (2*r)
  have cf : Continuous f := by change Continuous (fun x : ℝ => -2*sign*θ*Real.exp (2*x)); fun_prop
  have cX : Continuous X := by dsimp [X]; fun_prop
  have relate (v : ℝ) : f (s+v)=θ*X v := by dsimp [f,X,physicalTilt]; ring
  have bound (v : ℝ) (hv : v∈Ioo 0 h) : |X v|≤B := by
    dsimp [X,B]; rw [abs_mul,abs_mul,hsign,abs_of_pos (Real.exp_pos _)]
    rw [show |(-2:ℝ)|=2 by norm_num,mul_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show 2*(s+v)≤2*r by linarith [hv.2])) (show (0:ℝ)≤2 by norm_num)
  have ci : Continuous (fun v => w*(Real.exp (θ*X v)-1-θ*X v)) := by fun_prop
  have cum := stopped_cumulant_bound (B:=B) (fun _ => w) X hh le_rfl (hw.1.trans hw.2) t0 small
    (show 0≤B by dsimp [B]; positivity) (fun _ _ => hw) bound (ci.intervalIntegrable _ _)
  have split (v : ℝ) : w*(Real.exp (f (s+v))-1)=w*(Real.exp (θ*X v)-1-θ*X v)+(-sign*θ*w)*(2*Real.exp (2*(s+v))) := by
    rw [relate]; dsimp [X]; ring
  have lin : (∫ v in (0:ℝ)..h,2*Real.exp (2*(s+v)))=Real.exp (2*(s+h))-Real.exp (2*s) := by
    have id := integral_comp_add_left (a:=0) (b:=h) (fun v : ℝ => 2*Real.exp (2*v)) s
    simpa [exp_weight_integral] using id
  dsimp only
  rw [←shifted_primitive cf,←intervalIntegral.integral_const_mul]
  simp_rw [split]
  rw [intervalIntegral.integral_add (ci.intervalIntegrable _ _)
    ((show Continuous (fun v : ℝ => (-sign*θ*w)*(2*Real.exp (2*(s+v)))) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (-sign*θ*w),lin]
  change _≤ -sign*θ*w*(Real.exp (2*(s+h))-Real.exp (2*s))+budgetRate θ B M*h
  unfold budgetRate
  linarith [show θ^2*(B^2*M*h)/(2*(1-θ*B/3))=θ^2*B^2*M/(2*(1-θ*B/3))*h by ring]

theorem segment_wealth {s h r M w θ sign : ℝ} (hh : 0≤h) (hr : s+h≤r)
    (hw : w∈Icc 0 M) (t0 : 0≤θ) (hsign : |sign|=1) (small : θ*(2*Real.exp (2*r))<3) :
    let f := physicalTilt θ sign
    let K := budgetRate θ (2*Real.exp (2*r)) M
    Real.exp (sign*θ*(w*Real.exp (2*(s+h))-w*Real.exp (2*s))-K*h)≤quietFactor f w s h ∧
    Real.exp (sign*θ*((w-2)*Real.exp (2*(s+h))-w*Real.exp (2*s))-K*h)≤ringFactor f w s h := by
  have cum := segment_compensator hh hr hw t0 hsign small
  dsimp only at cum ⊢
  constructor
  · apply Real.exp_le_exp.mpr; linarith
  · unfold ringFactor quietFactor; rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr; dsimp [physicalTilt] at cum ⊢; linarith

end GTAll.Clocks
