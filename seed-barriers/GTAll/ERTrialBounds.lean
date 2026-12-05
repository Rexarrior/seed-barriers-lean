import GTAll.ERTrialIdentity
import GTAll.ERPoissonPeak

namespace GTAll.ERCenter

open Filter Set GTAll.Rows

/-- The manuscript's location formula in physical time. -/
noncomputable def prediction (c s r d : ℝ) :=
  let z₀ := c/(s*d^3)
  let A := c^2/(2*s*d^4)
  z₀-(r*d^3)*z₀^2/(2*(s*d^2))+A/(s*d^2)

/-- A + D₆ + D₇ + D₈ with the actual threshold-law coefficients. -/
noncomputable def expansion (c s r u d : ℝ) :=
  c^2/(2*s*d^4)-r*c^3/(6*s^3*d^6)+c^3/(2*s^2*d^7)+
  c^4/d^8*(-1/(4*s^2)+r^2/(8*s^5)-u/(24*s^4))

theorem trial_units {c s r u d e f : ℝ} (hs : s≠0) (hd : d≠0) :
    let p := coefficientData (1/d) c s r u e f
    (1/d)^3*location p=prediction c s r d ∧ target p=expansion c s r u d := by
  dsimp [prediction,expansion,target,highTerms,eighth,eighthNum,sixth,seventh,leadingHeight,
    location,displacement,cubicShift,quadraticShift,leading,coefficientData]
  constructor <;> field_simp <;> ring

theorem trial_bounds (c q L : ℝ) (hc : 0<c) (hq : 0<q) (large : 1+16*c/q<L) :
    ∃ E : ℝ,1≤E ∧ ∀ᶠ d : ℝ in atTop,∀ g : ℕ → ℝ,ThresholdLaw c q d g →
      let v := 1/d
      let t := d*prediction c (s g) (third g) d
      t∈Icc 0 (L*v^2) ∧ |numerator v g t|≤E*v^6 ∧
       |seedHeight v g t-expansion c (s g) (third g) (fourth g) d|≤2*E*v^9 := by
  let B := 32+c+2/q
  have qb : 0<2/q := by positivity
  have Lp : 0<L := by linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<16) hc) hq]
  obtain ⟨E,e1,bound⟩ := trial_uniform B
  refine ⟨E,e1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),inverse_small 1 1 (by decide) _ (half_pos hq),
    inverse_small E 2 (by decide) (c/4) (by positivity),inverse_small E 2 (by decide) 1 zero_lt_one,
    intensity_geometry c q L hc hq Lp] with d d1 qs smallC small1 geom
  intro g law
  let v := 1/d
  let S := s g
  let R := third g
  let K := fourth g
  let P (e f : ℝ) := coefficientData v c S R K e f
  let p₀ := P 0 0
  let X := location p₀
  let t := v^2*X
  have dp : 0<d := by linarith
  have vp : 0<v := one_div_pos.mpr dp
  have v1 : v≤1 := (div_le_one dp).mpr d1
  have coeff := coefficient_range law hc dp (by simpa using qs.le)
  have sp : 0<S := (half_pos hq).trans_le coeff.1
  have inv : 1/S≤2/q := by
    apply (div_le_div_iff₀ sp hq).mpr
    change _≤2*s g; linarith only [coeff.1]
  have g0 (j : ℕ) : |g j|≤1 := by rw [abs_of_nonneg (law.support j).1]; exact (law.support j).2
  have rb : |R|≤8 := by convert GTAll.Prescribed.abs_delta g0 3 0 using 1; norm_num
  have kb : |K|≤16 := by convert GTAll.Prescribed.abs_delta g0 4 0 using 1; norm_num
  have all (e f : ℝ) (he : |e|≤32) (hf : |f|≤32) (i : Coordinate) : |P e f i|≤B := by
    cases i <;> dsimp [P,coefficientData,B] <;>
      first | rw [abs_of_pos vp]; linarith | rw [abs_of_pos hc]; linarith |
        rw [abs_of_pos (one_div_pos.mpr sp)]; linarith | linarith only [he,hf,rb,kb,coeff.2,qb,hc]
  have disp := (bound p₀ (all 0 0 (by norm_num) (by norm_num))).1
  have leadingEq : leading p₀=c/S := by dsimp [leading,p₀,P,coefficientData]; ring
  have sl : S≤2 := (le_abs_self _).trans coeff.2
  have amin : c/2≤leading p₀ := by rw [leadingEq]; exact div_le_div_of_nonneg_left hc.le sp sl
  have amax : leading p₀≤2*c/q := by
    rw [leadingEq]; convert mul_le_mul_of_nonneg_left inv hc.le using 1 <;> ring
  have diff : |X-leading p₀| ≤ E/d^2 := by
    change |leading p₀+v^2*displacement p₀-leading p₀|≤_
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg v)]
    convert mul_le_mul_of_nonneg_left disp (sq_nonneg v) using 1; dsimp [v]; ring
  have Xlo : 0<X := by linarith only [(abs_le.mp diff).1,amin,smallC,hc]
  have Xhi : X<L := by
    have f : 2*c/q≤16*c/q := by gcongr; norm_num
    linarith only [(abs_le.mp diff).2,amax,small1,large,f]
  have mem : t∈Icc 0 (L*v^2) := ⟨mul_nonneg (sq_nonneg _) Xlo.le,by
    change v^2*X≤L*v^2; rw [mul_comm]; exact mul_le_mul_of_nonneg_right Xhi.le (sq_nonneg _)⟩
  obtain ⟨e,f,he,hf,eqF,eqD⟩ := poisson_fourth law mem.1
  let p := P e f
  have data := bound p (all e f he hf)
  have first : g 1=v-c*v^2 := by rw [law.first]; dsimp [v]; ring
  rw [first] at eqF eqD
  have ids := trial_ids v c S R K e f (response g t) (response (delta g) t) sp.ne' eqF eqD
  change v*(1-response g t)-(1-v*t)*response (delta g) t=v^6*stationarityError p ∧
    v*t-response g t-target p*(1-response g t)=v^9*heightError p at ids
  have units := trial_units (c:=c) (r:=R) (u:=K) (e:=e) (f:=f) sp.ne' dp.ne'
  have tu : d*prediction c S R d=t := by
    rw [← units.1]; change d*((1/d)^3*X)=(1/d)^2*X; field_simp; ring
  change d*prediction c S R d∈Icc 0 (L*v^2) ∧ |numerator v g (d*prediction c S R d)|≤_ ∧ _
  rw [tu]
  refine ⟨mem,?_,?_⟩
  · change |v*(1-response g t)-(1-v*t)*response (delta g) t|≤_
    rw [ids.1,abs_mul,abs_of_nonneg (pow_nonneg vp.le 6)]
    exact (mul_le_mul_of_nonneg_left data.2.1 (pow_nonneg vp.le 6)).trans_eq (mul_comm _ _)
  · have den := ((geom g law).den t mem).2
    have ds : (0:ℝ)<1-response g t := by linarith
    have eq : seedHeight v g t-expansion c S R K d= v^9*heightError p/(1-response g t) := by
      rw [← units.2]
      change (v*t-response g t)/(1-response g t)-target p=_
      rw [div_sub' ds.ne',div_left_inj' ds.ne',mul_comm (1-response g t) (target p)]; exact ids.2
    rw [eq,abs_div,abs_mul,abs_of_pos ds,abs_of_nonneg (pow_nonneg vp.le 9)]
    apply (div_le_iff₀ ds).mpr
    have u := mul_le_mul_of_nonneg_left data.2.2 (pow_nonneg vp.le 9)
    have w := mul_le_mul_of_nonneg_left (show 1/2≤1-response g t by linarith)
      (by positivity : 0≤2*E*v^9)
    nlinarith only [u,w]

end GTAll.ERCenter
