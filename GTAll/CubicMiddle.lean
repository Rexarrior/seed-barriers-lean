import GTAll.BlockHits

namespace GTAll.CubicPassage
open GTAll.CubicFold Set Filter
set_option autoImplicit false

theorem choose_middle {Bmax Kmax Lmin C : ℝ} (lp : 0<Lmin) (cp : 0≤C) :
    ∃ T ε : ℝ, 1≤T ∧ 0<ε ∧ ε≤1 ∧ Bmax≤Lmin*T^2/48 ∧ Kmax≤Lmin*T/24 ∧ C*ε≤Lmin/4 := by
  let T := max 1 (max (48*|Bmax|/Lmin) (24*|Kmax|/Lmin))
  let ε := min 1 (Lmin/(4*(C+1)))
  have t1 : 1≤T := le_max_left _ _
  have tp : 0≤T := by linarith
  have b : 48*|Bmax|≤T*Lmin := (div_le_iff₀ lp).mp ((le_max_left _ _).trans (le_max_right _ _))
  have k : 24*|Kmax|≤T*Lmin := (div_le_iff₀ lp).mp ((le_max_right _ _).trans (le_max_right _ _))
  have eps : 0<ε := lt_min (by norm_num) (div_pos lp (by positivity))
  have upper := (le_div_iff₀ (by positivity : 0<4*(C+1))).mp (show ε≤_ from min_le_right _ _)
  exact ⟨T,ε,t1,eps,min_le_left _ _,by nlinarith only [b,le_abs_self Bmax,mul_nonneg (mul_nonneg lp.le tp) (sub_nonneg.mpr t1)],
    by linarith only [k,le_abs_self Kmax,mul_comm T Lmin],by nlinarith only [upper,eps]⟩

/-- The signed quadratic term is absorbed uniformly into the cubic drift
    from T/d² up to ε/d, using the actual fourth-derivative Taylor bound. -/
theorem middle_drift {d B K L C T ε Bmax Kmax Lmin z : ℝ} {F : ℝ → ℝ}
    (full : Data (d^2) d B K L C F) (lp : 0<Lmin) (tp : 0<T) (cp : 0≤C) (ep : ε≤1) (d1 : 1≤d)
    (bandB : B≤Bmax) (bandK : |K|≤Kmax) (bandL : Lmin≤L)
    (bt : Bmax≤Lmin*T^2/48) (kt : Kmax≤Lmin*T/24) (ce : C*ε≤Lmin/4)
    (lower : T/d^2≤z) (upper : z≤ε/d) : Lmin/12*d^3*z^3≤F z-z := by
  have dp := full.dpos
  have zp : 0≤z := (div_pos tp (pow_pos dp 2)).le.trans lower
  have low := (div_le_iff₀ (pow_pos dp 2)).mp lower
  have high := (le_div_iff₀ dp).mp upper
  have int : z∈I (d^2) d := ⟨zp,by rw [div_self (pow_ne_zero 2 dp.ne')]; nlinarith only [high,ep,mul_nonneg zp (sub_nonneg.mpr d1)]⟩
  have taylor := (abs_le.mp (cubic_taylor full int).1).1
  have b0 : 48*B≤Lmin*(z*d^2)^2 := by
    nlinarith only [bandB,bt,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le low 2) lp.le]
  have bnd : B*z/d≤Lmin*d^3*z^3/48 := by
    apply (div_le_iff₀ dp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right b0 zp]
  have k0 : -Lmin*(z*d^2)/24≤K := by
    nlinarith only [neg_abs_le K,bandK,kt,mul_le_mul_of_nonneg_left low lp.le]
  have knd := mul_le_mul_of_nonneg_right k0 (mul_nonneg dp.le (sq_nonneg z))
  have c0 : C*(d*z)≤Lmin/4 := by nlinarith only [mul_le_mul_of_nonneg_left high cp,ce]
  have cnd := mul_le_mul_of_nonneg_right c0 (mul_nonneg (pow_nonneg dp.le 3) (pow_nonneg zp 3))
  have lnd := mul_le_mul_of_nonneg_right bandL (mul_nonneg (pow_nonneg dp.le 3) (pow_nonneg zp 3))
  have id : (1-B/d)*z=z-B*z/d := by ring
  rw [id] at taylor
  nlinarith only [taylor,bnd,knd,cnd,lnd]
end GTAll.CubicPassage
