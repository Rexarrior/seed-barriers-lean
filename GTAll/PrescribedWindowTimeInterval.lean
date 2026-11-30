import GTAll.PrescribedWindowPhysicalSandwich

namespace GTAll.ClockMargins
open Set GTAll.Clocks

/-- The change of parameter u=-log(1-s t_b) maps the entire closed
s-interval onto the full physical interval [0,u_G], including its endpoints.
Consequently the two infima in the printed physical sandwich coincide for
every sample path, without a continuity or attained-infimum assumption. -/
theorem scaled_clock_infimum {T t : ℝ} (Tn : 0≤T) (tp : 0<t) (early : T*t<1) (f : ℝ → ℝ) :
    (fun s => clockTime (s*t)) '' Icc 0 T = Icc 0 (clockTime (T*t)) ∧
    sInf ((fun s => f (clockTime (s*t))) '' Icc 0 T) = sInf (f '' Icc 0 (clockTime (T*t))) := by
  have mono : Monotone hitProb := by
    intro u v h
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1
  have ub := clock_inverse (mul_nonneg Tn tp.le) le_rfl early
  have image : (fun s => clockTime (s*t)) '' Icc 0 T=Icc 0 (clockTime (T*t)) := by
    ext u
    constructor
    · rintro ⟨s,hs,rfl⟩
      have bound := mul_le_mul_of_nonneg_right hs.2 tp.le
      exact ⟨(clock_inverse (mul_nonneg hs.1 tp.le) bound early).1,clock_mono bound early⟩
    · intro h
      have p := clock_time_hit h.1
      have cap := (mono h.2).trans_eq ub.2.1
      refine ⟨hitProb u/t,⟨div_nonneg p.1.1 tp.le,(div_le_iff₀ tp).mpr cap⟩,?_⟩
      change clockTime (hitProb u/t*t)=u
      rw [div_mul_cancel₀ _ tp.ne',p.2]
  refine ⟨image,?_⟩
  rw [←image,image_image]

end GTAll.ClockMargins
