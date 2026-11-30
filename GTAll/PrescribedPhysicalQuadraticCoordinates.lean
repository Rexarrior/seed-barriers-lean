import GTAll.PrescribedWindowTrueClockDrift
import GTAll.PrescribedBrownianUnits
import GTAll.TypedTaylor
namespace GTAll.Prescribed
open Set Real GTAll.Clocks GTAll.ClockMargins

/-- Physical exposure differs from its first-order Brownian time coordinate
by at most u R² on the whole compact interval, for every positive u. -/
theorem compact_time_coordinate {u R s : ℝ} (up : 0<u) (ss : s∈Icc 0 R) :
    let z := hitProb (s*u)
    0≤z ∧ z≤s*u ∧ |z/u-s|≤u*R^2 := by
  intro z
  let v := s*u
  have vn : 0≤v := mul_nonneg ss.1 up.le
  have zp : 0≤z := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr vn))
  have top : z≤v := by
    have l := Real.add_one_le_exp (-v)
    change 1-exp (-v)≤v
    linarith only [l]
  have den : 0<1+v := by linarith only [vn]
  have small : (exp v)⁻¹≤(1+v)⁻¹ := inv_anti₀ den ((add_comm ..).trans_le (Real.add_one_le_exp v))
  have lower : v-v^2≤z := by
    have lower' : v-v^2≤1-(1+v)⁻¹ := by
      rw [←one_div,le_sub_comm,div_le_iff₀ den]
      nlinarith only [pow_nonneg vn 3]
    change v-v^2≤1-exp (-v)
    rw [exp_neg]
    linarith only [lower',small]
  refine ⟨zp,top,?_⟩
  have mz : z/u≤s := (div_le_iff₀ up).mpr top
  rw [abs_of_nonpos (sub_nonpos.mpr mz),neg_sub]
  apply (sub_le_iff_le_add).mpr
  apply (mul_le_mul_right up).mp
  rw [add_mul,div_mul_cancel₀ _ up.ne']
  have pow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ss.1 ss.2 2) (sq_nonneg u)
  dsimp only [v] at lower
  nlinarith only [lower,pow]

/-- Compact physical-clock version of the quadratic expansion with
all scale identities substituted. The finite Taylor remainder is paid
by the original list K and the positive physical time coordinate. -/
theorem physical_quadratic_remainder {n K b M R : ℝ} (np : 0<n) (kp : 0<K) (mp : 0≤M)
    (F : ℝ → ℝ) (sm : ContDiff ℝ 3 F) (zero : F 0=0) (one : deriv F 0=1-b)
    (two : iteratedDeriv 2 F 0=K) (third : ∀ z∈Icc 0 1,|iteratedDeriv 3 F z|≤M)
    {s : ℝ} (ss : s∈Icc 0 R) :
    let a := brownianSeedUnit n K
    let u := brownianClockUnit n K
    let z := hitProb (s*u)
    let y := z/u
    |n/a*(F z-z)-(-(b*a)*y+y^2/2)|≤M/K*u*R^3/2 := by
  intro a u z y
  obtain ⟨ap,up,_,nu,ku,_,_⟩ := brownian_units np kp
  change n*u=a^2 at nu
  change n*K*u^2=a at ku
  have coord := compact_time_coordinate up ss
  have z1 : z≤1 := sub_le_self _ (exp_pos _).le
  have jet := GTAll.TypedMargin.quadratic_error sm zero one two mp third ⟨coord.1,z1⟩
  have yid : z=y*u := (div_mul_cancel₀ z up.ne').symm
  have line : n/a*z=a*y := by
    calc _ = n*u/a*y := by rw [yid]; ring
         _ = _ := by rw [nu]; field_simp; ring
  have par : n/a*(K*z^2)=y^2 := by
    calc _ = (n*K*u^2/a)*y^2 := by rw [yid]; ring
         _ = _ := by rw [ku,div_self ap.ne',one_mul]
  have factor : n/a*(F z-z)-(-(b*a)*y+y^2/2)=n/a*(F z-z+b*z-K*z^2/2) := by
    linear_combination -b*line + par/2
  rw [factor,abs_mul,abs_of_pos (div_pos np ap)]
  have maxz : z≤R*u := coord.2.1.trans (mul_le_mul_of_nonneg_right ss.2 up.le)
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ coord.1 maxz 3) mp
  have scale : n/a*(M*(R*u)^3/2)=M/K*u*R^3/2 := by
    calc _ = (n*K*u^2/a)*(M/K*u*R^3/2) := by field_simp [kp.ne']; ring
         _ = _ := by rw [ku,div_self ap.ne',one_mul]
  exact (mul_le_mul_of_nonneg_left (jet.trans (div_le_div_of_nonneg_right m (by norm_num))) (div_pos np ap).le).trans_eq scale
end GTAll.Prescribed
