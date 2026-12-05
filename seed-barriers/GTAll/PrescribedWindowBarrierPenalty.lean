import GTAll.PrescribedTheorem

namespace GTAll.Prescribed
open Set Real

/-- The two deterministic estimates in eq:pw-penalty converted into the
physical drift units. The response and the empirical barrier use the *same*
F. Curvature and stationarity are precisely the local barrier properties. -/
theorem positive_deficit_penalty {F : ℝ → ℝ} {n d β R b K z₀ s x X : ℝ}
    (np : 0<n) (dp : 0<d) (bp : 0<b) (b1 : b≤1/12) (kp : 0<K)
    (spec : Barrier β R b K F z₀) (sm : ContDiff ℝ 3 F) (f0 : F 0=0) (f1 : deriv F 0=1-b)
    (curv : ∀ y∈Icc 0 R,iteratedDeriv 2 F y∈Icc (K/2) (3*K/2))
    (sRange : s∈Icc 0 16) (inside : 16*(b/K)≤R) (early : 16*(b/K)≤1/2) (coord : |x|≤X) :
    let t := b/K
    let z := s*t
    let w := sqrt (n*t)
    let σ := d*w
    let A := GTAll.barrier F z₀
    let D a := n*d*(1-z)*GTAll.drift F (a/n) z
    let Λ := n*b^3/K
    sqrt Λ*(s-z₀/t)^2/16 ≤ D (n*A)/σ ∧
    |(D (n*A+x*w)-D (n*A))/σ-x|≤48*X*t := by
  intro t z w σ A D Λ
  have tp : 0<t := div_pos bp kp
  have wp : 0<w := sqrt_pos.mpr (mul_pos np tp)
  have sqw : w^2=n*t := sq_sqrt (mul_nonneg np.le tp.le)
  have zcap : z≤16*t := mul_le_mul_of_nonneg_right sRange.2 tp.le
  have zn : 0≤z := mul_nonneg sRange.1 tp.le
  have zr : z∈Icc 0 R := ⟨zn,zcap.trans inside⟩
  have zhalf := zcap.trans early
  have dnorm : D (n*A)/σ = n*(1-z)*GTAll.drift F A z/w := by
    dsimp only [D,σ]; rw [mul_div_cancel_left₀ _ np.ne']; field_simp; ring
  have q := ((spec.positive bp).2.2.2 z zr).1
  have root : sqrt Λ=b*w := by
    have id : Λ=(b*w)^2 := by dsimp [Λ]; rw [mul_pow,sqw]; dsimp [t]; ring
    rw [id,sqrt_sq (mul_nonneg bp.le wp.le)]
  have scale : n*K*t^2/w=b*w := by
    apply (div_eq_iff wp.ne').mpr
    rw [show b*w*w=b*w^2 by ring,sqw]; dsimp [t]; field_simp; ring
  have scaled : z-z₀=t*(s-z₀/t) := by dsimp only [z]; field_simp
  constructor
  · rw [dnorm,root]
    have base : 0≤K*(z-z₀)^2/8 := by positivity
    have qn := base.trans q
    have mul := mul_le_mul (show 1/2≤1-z by linarith) q base (by linarith : 0≤1-z)
    have bound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mul np.le) wp.le
    apply le_trans _ (bound.trans_eq (by ring))
    rw [scaled,←scale]
    ring_nf; exact le_rfl
  · have taylor := (taylor_sandwich sm (show (0:ℝ)∈Icc 0 R from ⟨le_rfl,zn.trans zr.2⟩) zr curv).2
    rw [f0,f1,sub_zero,sub_zero] at taylor
    have Kz : K*z≤16*b := (mul_le_mul_of_nonneg_left zcap kp.le).trans_eq (by dsimp [t]; field_simp)
    have cap := mul_le_mul_of_nonneg_right Kz zn
    have price := mul_le_mul_of_nonneg_right b1 zn
    have fu : F z≤2*z := by nlinarith only [taylor,cap,price,mul_nonneg bp.le zn]
    have tlo := (taylor_sandwich sm (show (0:ℝ)∈Icc 0 R from ⟨le_rfl,zn.trans zr.2⟩) zr curv).1
    rw [f0,f1,sub_zero,sub_zero] at tlo
    have fn : 0≤F z := by nlinarith only [tlo,mul_nonneg (by linarith : 0≤1-b) zn,mul_nonneg kp.le (sq_nonneg z)]
    have xeq : (D (n*A+x*w)-D (n*A))/σ-x = x*((1-z)*(1-F z)-1) := by
      dsimp only [D,σ,GTAll.drift]; field_simp [np.ne',dp.ne',wp.ne']; ring
    rw [xeq,abs_mul]
    have miss : |(1-z)*(1-F z)-1|≤3*z := by
      apply abs_le.mpr
      constructor
      · nlinarith only [fu,mul_nonneg zn fn]
      · nlinarith only [mul_nonneg (by linarith : 0≤1-z) fn,zn]
    have xn := (abs_nonneg x).trans coord
    calc _ ≤ X*(3*z) := mul_le_mul coord miss (abs_nonneg _) xn
         _ ≤ X*(3*(16*t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zcap (by norm_num)) xn
         _ = _ := by ring

end GTAll.Prescribed
