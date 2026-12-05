import GTAll.CubicPeak

namespace GTAll.CubicFold
open Set

variable {T d B K L C : ℝ} {F : ℝ → ℝ}

theorem drift_jet (h : Data T d B K L C F) {z : ℝ} (hz : z ∈ I T d) (a : ℝ) :
    der 1 T d (drift F a) z = (1-a)*der 1 T d F z-1 ∧
    der 2 T d (drift F a) z = (1-a)*der 2 T d F z := by
  have hu := uniqueDiffOn_Icc (div_pos h.Tpos (sq_pos_of_pos h.dpos))
  have eq (x : ℝ) (hx : x ∈ I T d) : der 1 T d (drift F a) x = (1-a)*der 1 T d F x-1 := by
    have dF : HasDerivWithinAt F (der 1 T d F x) (I T d) x := by
      simpa only [der,iteratedDerivWithin_zero] using within_derivative h 0 (by decide) hx
    have hh := (((hasDerivAt_const x a).hasDerivWithinAt).add (dF.const_mul (1-a))).sub
      (hasDerivAt_id x).hasDerivWithinAt
    simpa only [der,iteratedDerivWithin_one,zero_add,id_eq,drift] using hh.derivWithin (hu x hx)
  refine ⟨eq z hz,?_⟩
  have dd := ((within_derivative h 1 (by decide) hz).const_mul (1-a)).sub
    ((hasDerivAt_const z (1:ℝ)).hasDerivWithinAt (s := I T d))
  change iteratedDerivWithin (1+1) (drift F a) (I T d) z = _
  rw [iteratedDerivWithin_succ]
  change derivWithin (der 1 T d (drift F a)) (I T d) z = _
  rw [derivWithin_congr (fun x hx => eq x hx) (eq z hz)]
  simpa only [sub_zero] using dd.derivWithin (hu z hz)

theorem double_zero (h : Data T d B K L C F) {s : ℝ} (hs : s ∈ I T d)
    (hs1 : s < 1) (hf : F s < 1) (hj : J T d F s = 0) (hcur : 0 < der 2 T d F s) :
    let a := barrier F s
    a < 1 ∧ drift F a s = 0 ∧ der 1 T d (drift F a) s = 0 ∧
    der 2 T d (drift F a) s = (1-a)*der 2 T d F s ∧ 0 < der 2 T d (drift F a) s := by
  dsimp only
  have ha : barrier F s < 1 := (div_lt_one (sub_pos.mpr hf)).mpr (by linarith)
  have e := drift_jet h hs (barrier F s)
  refine ⟨ha,by rw [drift_factor F _ _ hf.ne,sub_self,mul_zero],?_,e.2,
    e.2 ▸ mul_pos (sub_pos.mpr ha) hcur⟩
  rw [e.1]; unfold barrier; unfold J at hj
  field_simp [sub_ne_zero.mpr hf.ne']; nlinarith only [hj]

theorem perturbed_margins {s r m γ u : ℝ} (hr : 0 < r) (hm : 0 < m) (hg : 0 < γ)
    (hs : s ∈ I T d) (den : ∀ z ∈ I T d, 1/2 ≤ 1-F z)
    (hmax : ∀ z ∈ I T d, barrier F z ≤ barrier F s)
    (hval : m*r/2 ≤ barrier F s) (hu : |u| ≤ γ*m*r/4) :
    (∀ z ∈ I T d, γ*m*r/8 ≤ drift F ((1+γ)*barrier F s+u) z) ∧
    drift F ((1-γ)*barrier F s+u) s ≤ -(γ*m*r/8) := by
  have hp : 0 ≤ γ*m*r/4 := by positivity
  have b := mul_le_mul_of_nonneg_left hval hg.le
  constructor
  · intro z hz
    rw [drift_factor F _ _ (by linarith [den z hz])]
    have hmar : γ*m*r/4 ≤ (1+γ)*barrier F s+u-barrier F z := by
      linarith [(abs_le.mp hu).1,hmax z hz]
    nlinarith only [mul_le_mul (den z hz) hmar hp (by linarith [den z hz] : 0 ≤ 1-F z)]
  · rw [drift_factor F _ _ (by linarith [den s hs])]
    have hmar : γ*m*r/4 ≤ barrier F s-((1-γ)*barrier F s+u) := by
      linarith [(abs_le.mp hu).2]
    nlinarith only [mul_le_mul (den s hs) hmar hp (by linarith [den s hs] : 0 ≤ 1-F s)]

end GTAll.CubicFold
