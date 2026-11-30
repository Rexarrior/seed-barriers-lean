import GTAll.ClockScaleBounds

namespace GTAll.ClockMargins
open MeasureTheory Finset GTAll.Clocks
set_option autoImplicit false

/-- Bounds on the real drift time, variance, seed sampling and jump correction
    imply a uniform estimate for the *literal* right side of queue_concentration. -/
theorem exponent_cost (v j a w A U : ℝ) (vp : 0≤v) (jp : 0≤j) (ap : 0≤a) (wp : 0≤w)
    (Ap : 0≤A) :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ {e M r n d D V k N : ℝ} (full : Prop) [Decidable full],
    0<e → 0<M → 0≤r → r≤U → 0<n → 0<d → 1≤D → 0≤V → 0<k → 0≤N →
    let unit := e^2*d^5/n
    V≤v*unit → D*e≤j*unit → 2*k*D^2≤a*unit → M*r≤w*unit → N≤A*(1+d^2) →
      2*Real.exp (-(e^2)/(2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3)))+
      2*N*(Real.exp (-(e^2)/(2*(V+D*e/3)))+(if full then 0 else Real.exp (-(e^2)/(2*k*D^2))))≤
      C*(1+d^2)*Real.exp (-c*(n/d^5)) := by
  let E4 := Real.exp (4*U)
  let E2 := Real.exp (2*U)
  let K := 1+8*E4*w+4*E2*j+2*v+2*j+a
  have e4 : 0<E4 := Real.exp_pos _
  have e2 : 0<E2 := Real.exp_pos _
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨2+4*A,1/K,by positivity,by positivity,?_⟩
  intro e M r n d D V k N full _ ep mp r0 rU np dp d1 v0 k0 N0
  let z := e^2*d^5/n
  have zp : 0<z := by dsimp [z]; positivity
  dsimp only; intro vb jump seed time points
  have Dp : 0<D := by linarith
  have ecap := (le_mul_of_one_le_left ep.le d1).trans jump
  have h4 : Real.exp (4*r)≤E4 := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (2*r)≤E2 := Real.exp_le_exp.mpr (by linarith)
  have pair := mul_le_mul h4 time (mul_nonneg mp.le r0) e4.le
  have work := mul_le_mul h2 ecap ep.le e2.le
  change _ ≤ E4*(w*z) at pair
  change _ ≤ E2*(j*z) at work
  change _ ≤ v*z at vb
  change _ ≤ j*z at jump
  have table := queue_exponents (e:=e) (a:=k) (D:=D) (V:=V) (r:=r) (M:=M) (N:=N) (K:=K) (n:=n)
    ep dp kp N0 full (by positivity) (by positivity) (by positivity)
  have kW : 8*E4*w+4*E2*j≤K := by dsimp [K]; linarith
  have kV : 2*v+2*j≤K := by dsimp [K]; linarith [mul_nonneg e4.le wp,mul_nonneg e2.le jp]
  have kS : a≤K := by dsimp [K]; linarith [mul_nonneg e4.le wp,mul_nonneg e2.le jp]
  have bx : 0≤Real.exp (2*r)*e := by positivity
  have bz : 0≤D*e := by positivity
  apply (table (by apply le_trans _ (mul_le_mul_of_nonneg_right kW zp.le); nlinarith only [pair,work,bx])
    (by apply le_trans _ (mul_le_mul_of_nonneg_right kV zp.le); nlinarith only [vb,jump,bz])
    (seed.trans (mul_le_mul_of_nonneg_right kS zp.le))).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith only [points,sq_nonneg d]

end GTAll.ClockMargins
