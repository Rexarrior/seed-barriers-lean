import GTAll.CubicUniform
import GTAll.CubicTangent

namespace GTAll.CubicFold
open Set

/-- Both zeros and their scale-normalized errors, for an arbitrary requested
    accuracy. Their uniqueness also holds on the whole stated interval. -/
structure Split (T d : ℝ) (F : ℝ → ℝ) (s u ε a b : ℝ) : Prop where
  left : a ∈ Ioo 0 s
  right : b ∈ Ioo s (T/d^2)
  roots : drift F (barrier F s+u) a=0 ∧ drift F (barrier F s+u) b=0
  all_roots : ∀ x ∈ I T d, drift F (barrier F s+u) x=0 ↔ x=a ∨ x=b
  left_error : |(s-a)/width T d F s u-1| ≤ ε
  right_error : |(b-s)/width T d F s u-1| ≤ ε

variable {T d B K L C c M s u : ℝ} {F : ℝ → ℝ}

theorem width_control (h : Data T d B K L C F) (H : Certificate c M T d B K L F s)
    (hc : 0 < c) (hu : u < 0) :
    0 < width T d F s u ∧ (d^2*width T d F s u)^2 ≤ (8/c)*(|u| *d^3) := by
  have hd := h.dpos
  have mem : s ∈ I T d := ⟨H.peak.interior.1.le,H.peak.interior.2.le⟩
  have rf := H.response s mem
  have ca : c*d/2 ≤ der 2 T d F s := H.curvature_low
  have sha := H.seed_high
  have hc' : 0 < der 2 T d F s := (by positivity : 0 < c*d/2).trans_le ca
  have wa : 0 < 1-barrier F s := by linarith
  have wf : 0 < 1-F s := by linarith [rf.2.2]
  have au := abs_pos.mpr hu.ne
  have wd : 0 < 2*(1-F s)*|u|/((1-barrier F s)*der 2 T d F s) := by positivity
  refine ⟨Real.sqrt_pos.mpr wd,?_⟩
  rw [mul_pow,width,Real.sq_sqrt wd.le]
  have den : c*d/4 ≤ (1-barrier F s)*der 2 T d F s := by
    nlinarith only [mul_le_mul (show 1/2 ≤ 1-barrier F s by linarith) ca (by positivity) wa.le]
  have num : 2*(1-F s)*|u| ≤ 2*|u| := by nlinarith only [mul_nonneg rf.1 au.le]
  have bd := div_le_div₀ (by positivity : 0 ≤ 2*|u|) num (by positivity : 0 < c*d/4) den
  apply (mul_le_mul_of_nonneg_left bd (sq_nonneg (d^2))).trans_eq
  field_simp; ring

theorem split_brackets (h : Data T d B K L C F) (H : Certificate c M T d B K L F s)
    (hc : 0 < c) (hM : 1 ≤ M) (hu : u < 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/2)
    (room : 2*(d^2*width T d F s u) < c/2)
    (smallF : 4*M/d^2 ≤ q/8)
    (smallC : 2*M/d + 2*M*(d^2*width T d F s u) ≤ (c/2)*(q/8)) :
    ∃ a b, Split T d F s u q a b := by
  let w := width T d F s u
  change 2*M/d + 2*M*(d^2*w) ≤ c/2*(q/8) at smallC
  have hw : 0 < w := (width_control h H hc hu).1
  have hd := h.dpos
  have hd2 := sq_pos_of_pos hd
  have M0 : 0 ≤ M := by linarith
  have hs := H.peak.interior
  have sm : s ∈ I T d := ⟨hs.1.le,hs.2.le⟩
  have rfs := H.response s sm
  have af : barrier F s < 1 := by linarith [H.seed_high]
  have fs : F s < 1 := by linarith [rfs.2.2]
  have cur := H.curvature_low
  have cp : 0 < der 2 T d F s := lt_of_lt_of_le (by positivity) cur
  have cup : c/2 ≤ der 2 T d F s/d := (le_div_iff₀ hd).mpr (by linarith only [cur])
  have inside (z : ℝ) (hz : |z-s| ≤ 2*w) : z ∈ Ioo 0 (T/d^2) := by
    have low := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hd2.le
    have hi := mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hd2.le
    have z0 : 0 < d^2*z := by linarith [H.left_gap]
    exact ⟨pos_of_mul_pos_right z0 hd2.le,(lt_div_iff₀ hd2).mpr (by linarith [H.right_gap])⟩
  have resid (z k : ℝ) (hz : |z-s|=k*w) (hk : 0 < k) (hk2 : k ≤ 2) :
      |drift F (barrier F s+u) z/((1-F s)*|u|)-(k^2-1)| ≤ (k^2+1)*(q/8) := by
    have near : |z-s| ≤ 2*w := hz.trans_le (mul_le_mul_of_nonneg_right hk2 hw.le)
    have zi := inside z near
    have zm : z ∈ I T d := ⟨zi.1.le,zi.2.le⟩
    have sz : s ≠ z := by intro e; rw [e,sub_self,abs_zero] at hz; linarith [mul_pos hk hw]
    have eq : (z-s)^2 = k^2*(width T d F s u)^2 := by
      rw [← sq_abs (z-s),hz,mul_pow]
    obtain ⟨y,hy,ident⟩ := split_identity h hs zi sz H.peak.stationary fs af cp hu eq
    have yn : |y-s| ≤ 2*w := by
      rcases le_total s z with e | e
      · rw [min_eq_left e,max_eq_right e] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]; linarith [(abs_le.mp near).2,hy.2]
      · rw [min_eq_right e,max_eq_left e] at hy
        rw [abs_of_nonpos (sub_nonpos.mpr hy.2.le)]; linarith [(abs_le.mp near).1,hy.1]
    have yi := inside y yn
    have uy := H.local_curvature y ⟨yi.1.le,yi.2.le⟩
    have us := H.local_curvature s sm
    have e1 : |der 2 T d F y/der 2 T d F s-1| ≤ q/8 := by
      have ly := mul_le_mul_of_nonneg_left (abs_le.mp yn).2 (mul_nonneg H.L_band.1.le hd2.le)
      have ls := mul_le_mul_of_nonneg_left (abs_le.mp yn).1 (mul_nonneg H.L_band.1.le hd2.le)
      have big := mul_le_mul_of_nonneg_right H.L_band.2 (mul_nonneg hd2.le hw.le)
      have eps := mul_le_mul_of_nonneg_right cup (show 0 ≤ q/8 by positivity)
      have delta : |der 2 T d F y/d-der 2 T d F s/d| ≤ der 2 T d F s/d*(q/8) := by
        rw [abs_le]
        constructor
        · linear_combination (abs_le.mp uy).1 + (abs_le.mp us).2 + ls + 2*big + smallC + eps
        · linear_combination (abs_le.mp uy).2 + (abs_le.mp us).1 + ly + 2*big + smallC + eps
      have ratio : der 2 T d F y/der 2 T d F s-1 =
          (der 2 T d F y/d-der 2 T d F s/d)/(der 2 T d F s/d) := by field_simp
      rw [ratio,abs_div,abs_of_pos (div_pos cp hd),div_le_iff₀ (div_pos cp hd)]
      linarith only [delta]
    have e2 : |(1-F z)/(1-F s)-1| ≤ q/8 := by
      have iden : (1-F z)/(1-F s)-1 = (F s-F z)/(1-F s) := by field_simp [sub_ne_zero.mpr fs.ne']
      rw [iden,abs_div,abs_of_pos (sub_pos.mpr fs),div_le_iff₀ (sub_pos.mpr fs)]
      have ez := H.response z zm
      have sy := mul_le_mul_of_nonneg_right rfs.2.2 (show 0 ≤ q/8 by positivity)
      have id' : 4*M/d^2=4*(M/d^2) := by ring
      rw [id'] at smallF
      rw [abs_le]; constructor <;> linarith [ez.1,ez.2.1,rfs.1,rfs.2.1]
    rw [ident,show k^2*(der 2 T d F y/der 2 T d F s)-(1-F z)/(1-F s)-(k^2-1) =
        k^2*(der 2 T d F y/der 2 T d F s-1)-((1-F z)/(1-F s)-1) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg k)]
    linarith only [mul_le_mul_of_nonneg_left e1 (sq_nonneg k),e2]
  let lo := (1-q)*w
  let hi := (1+q)*w
  have pl : 0 < lo := mul_pos (by linarith) hw
  have ph : 0 < hi := mul_pos (by linarith) hw
  have lh : lo < hi := mul_lt_mul_of_pos_right (by linarith) hw
  have test (z : ℝ) (hlo : |z-s|=lo) : drift F (barrier F s+u) z < 0 := by
    have v := (abs_le.mp (resid z (1-q) hlo (by linarith) (by linarith))).2
    have a : (1-q)^2 ≤ 1 := by nlinarith [mul_nonneg hq.le (show 0 ≤ 1-q by linarith)]
    have hneg : drift F (barrier F s+u) z/((1-F s)*|u|)<0 := by
      nlinarith only [v,mul_le_mul_of_nonneg_right a hq.le,mul_le_mul_of_nonneg_right hq1 hq.le,hq]
    simpa using (div_lt_iff₀ (mul_pos (sub_pos.mpr fs) (abs_pos.mpr hu.ne))).mp hneg
  have test' (z : ℝ) (hhi : |z-s|=hi) : 0 < drift F (barrier F s+u) z := by
    have v := (abs_le.mp (resid z (1+q) hhi (by linarith) (by linarith))).1
    have a : (1+q)^2 ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 1-q by linarith) (show 0 ≤ 3+q by linarith)]
    have hpos : 0 < drift F (barrier F s+u) z/((1-F s)*|u|) := by
      nlinarith only [v,mul_le_mul_of_nonneg_right a hq.le,sq_nonneg q,hq]
    simpa using (lt_div_iff₀ (mul_pos (sub_pos.mpr fs) (abs_pos.mpr hu.ne))).mp hpos
  have negabs (v : ℝ) (hv : 0 ≤ v) : |s-v-s|=v := by rw [show s-v-s = -v by ring,abs_neg,abs_of_nonneg hv]
  have posabs (v : ℝ) (hv : 0 ≤ v) : |s+v-s|=v := by rw [add_sub_cancel_left,abs_of_nonneg hv]
  have hiw : hi ≤ 2*w := mul_le_mul_of_nonneg_right (by linarith) hw.le
  have il := inside (s-hi) ((negabs hi ph.le).trans_le hiw)
  have ir := inside (s+hi) ((posabs hi ph.le).trans_le hiw)
  have cd : ContinuousOn (drift F (barrier F s+u)) (I T d) :=
    (continuousOn_const.add (continuousOn_const.mul h.smooth.continuousOn)).sub continuousOn_id
  obtain ⟨a,pa,ha⟩ := intermediate_value_Icc' (show s-hi ≤ s-lo by linarith)
    (cd.mono (Icc_subset_Icc il.1.le (show s-lo ≤ T/d^2 by linarith [hs.2])))
    (show (0:ℝ) ∈ Icc _ _ from ⟨(test _ (negabs lo pl.le)).le,(test' _ (negabs hi ph.le)).le⟩)
  obtain ⟨b,pb,hb⟩ := intermediate_value_Icc (show s+lo ≤ s+hi by linarith)
    (cd.mono (Icc_subset_Icc (show 0 ≤ s+lo by linarith [hs.1]) ir.2.le))
    (show (0:ℝ) ∈ Icc _ _ from ⟨(test _ (posabs lo pl.le)).le,(test' _ (posabs hi ph.le)).le⟩)
  have ai : a ∈ Ioo 0 s := ⟨il.1.trans_le pa.1,by linarith [pa.2]⟩
  have bi : b ∈ Ioo s (T/d^2) := ⟨by linarith [pb.1],pb.2.trans_lt ir.2⟩
  change s-(1+q)*w ≤ a ∧ a ≤ s-(1-q)*w at pa
  change s+(1-q)*w ≤ b ∧ b ≤ s+(1+q)*w at pb
  have val (x : ℝ) (hx : x ∈ I T d) (eq : drift F (barrier F s+u) x=0) :
      barrier F x=barrier F s+u := by
    rw [drift_factor F _ _ (by linarith [(H.response x hx).2.2])] at eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by linarith [(H.response x hx).2.2]))).symm
  refine ⟨a,b,ai,bi,⟨ha,hb⟩,?_,?_,?_⟩
  · intro x hx
    constructor
    · intro eq
      rcases le_total x s with xle | xge
      · exact Or.inl (H.peak.left.injOn ⟨hx.1,xle⟩ ⟨ai.1.le,ai.2.le⟩
          ((val x hx eq).trans (val a ⟨ai.1.le,ai.2.le.trans hs.2.le⟩ ha).symm))
      · exact Or.inr (H.peak.right.injOn ⟨xge,hx.2⟩ ⟨bi.1.le,bi.2.le⟩
          ((val x hx eq).trans (val b ⟨hs.1.le.trans bi.1.le,bi.2.le⟩ hb).symm))
    · rintro (rfl|rfl) <;> assumption
  · rw [abs_le]; constructor
    · have bnd : (1-q)*w ≤ s-a := by linarith [pa.2]
      linarith [(le_div_iff₀ hw).mpr bnd]
    · have bnd : s-a ≤ (1+q)*w := by linarith [pa.1]
      linarith [(div_le_iff₀ hw).mpr bnd]
  · rw [abs_le]; constructor
    · have bnd : (1-q)*w ≤ b-s := by linarith [pb.1]
      linarith [(le_div_iff₀ hw).mpr bnd]
    · have bnd : b-s ≤ (1+q)*w := by linarith [pb.2]
      linarith [(div_le_iff₀ hw).mpr bnd]

end GTAll.CubicFold
