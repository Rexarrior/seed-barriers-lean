import Mathlib.Topology.Order.Lattice
import GTAll.CubicTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace GTAll.CubicFold
open Set

noncomputable def D (B K L : ℝ) := Real.sqrt (K^2+2*L*B)
noncomputable def S (B K L : ℝ) := (-K+D B K L)/L
noncomputable def A (B K L : ℝ) := P B K L (S B K L)

theorem geometry {B K L T : ℝ} (hb : 0 < B) (hl : 0 < L) (ht : 0 < T) (hend : Q B K L T < -1) :
    0 < S B K L ∧ S B K L < T ∧ 0 < D B K L ∧ 0 < A B K L ∧ 0 < K+D B K L ∧
    K+L*S B K L = D B K L ∧ Q B K L (S B K L) = 0 ∧
    A B K L = K*(S B K L)^2/2+L*(S B K L)^3/3 ∧
    (∀ x, Q B K L x = (S B K L-x)*(K+D B K L+L*x)/2) ∧
    (∀ x ≥ 0, P B K L x ≤ A B K L) := by
  obtain ⟨hs,hd,hrel,he,hA,hpos,hmax⟩ := cubic_profile B K L hb hl
  change 0 < S B K L at hs
  change 0 < D B K L at hd
  change K+L*S B K L = D B K L at hrel
  change B-K*S B K L-L*(S B K L)^2/2=0 at he
  have hab : |K| < D B K L := by
    apply (Real.lt_sqrt (abs_nonneg K)).mpr
    rw [sq_abs]; linarith [mul_pos hl hb]
  have hk : 0 < K+D B K L := by linarith [neg_abs_le K]
  have fac (x : ℝ) : Q B K L x = (S B K L-x)*(K+D B K L+L*x)/2 := by
    rw [← hrel]; unfold Q; nlinarith only [he]
  have hst : S B K L < T := by
    by_contra! hn
    rw [fac] at hend
    nlinarith only [hend,mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hk.le (mul_nonneg hl.le ht.le))]
  refine ⟨hs,hst,hd,hpos,hk,hrel,he,hA,fac,?_⟩
  intro x hx
  by_cases h : x=S B K L
  · rw [h]; rfl
  · exact (hmax x hx h).le

abbrev Params := ℝ × ℝ × ℝ
def box (B₀ B₁ K₀ L₀ L₁ : ℝ) : Set Params := Icc B₀ B₁ ×ˢ (Icc (-K₀) K₀ ×ˢ Icc L₀ L₁)

/-- The scaled maximizer stays uniformly inside the interval. The stability
    coefficient K+D is also uniformly positive throughout a signed-K band. -/
theorem uniform_geometry {B₀ B₁ K₀ L₀ L₁ T : ℝ} (hb : 0 < B₀) (hl : 0 < L₀)
    (ht : 0 < T) (hne : (box B₀ B₁ K₀ L₀ L₁).Nonempty)
    (hend : ∀ p ∈ box B₀ B₁ K₀ L₀ L₁, Q p.1 p.2.1 p.2.2 T < -1) :
    ∃ c U : ℝ, 0 < c ∧ 1 ≤ U ∧ ∀ p ∈ box B₀ B₁ K₀ L₀ L₁,
      let s := S p.1 p.2.1 p.2.2
      let v := D p.1 p.2.1 p.2.2
      let a := A p.1 p.2.1 p.2.2
      c ≤ s ∧ s ≤ T-c ∧ c ≤ v ∧ v ≤ U ∧ c ≤ a ∧ a ≤ U ∧ c ≤ p.2.1+v := by
  let W := box B₀ B₁ K₀ L₀ L₁
  let root (p : Params) := S p.1 p.2.1 p.2.2
  let cur (p : Params) := D p.1 p.2.1 p.2.2
  let val (p : Params) := A p.1 p.2.1 p.2.2
  let low (p : Params) := min (root p) (min (T-root p) (min (cur p) (min (val p) (p.2.1+cur p))))
  let high (p : Params) := max 1 (max (cur p) (val p))
  have compact : IsCompact W := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have lc : ContinuousOn (fun p : Params => p.2.2) W := (continuous_snd.comp continuous_snd).continuousOn
  have kc : ContinuousOn (fun p : Params => p.2.1) W := (continuous_fst.comp continuous_snd).continuousOn
  have bc : ContinuousOn (fun p : Params => p.1) W := continuous_fst.continuousOn
  have cv : ContinuousOn cur W := by
    unfold cur D
    exact Real.continuous_sqrt.comp_continuousOn ((kc.pow 2).add ((continuousOn_const.mul lc).mul bc))
  have cr : ContinuousOn root W := (kc.neg.add cv).div lc (fun p hp => (hl.trans_le hp.2.2.1).ne')
  have ca : ContinuousOn val W := ((bc.mul cr).sub ((kc.mul (cr.pow 2)).div_const 2)).sub
    ((lc.mul (cr.pow 3)).div_const 6)
  have cm : ContinuousOn low W := cr.inf ((continuousOn_const.sub cr).inf (cv.inf (ca.inf (kc.add cv))))
  have cx : ContinuousOn high W := continuousOn_const.sup (cv.sup ca)
  obtain ⟨i,hi,hiMin⟩ := compact.exists_isMinOn hne cm
  obtain ⟨j,hj,hjMax⟩ := compact.exists_isMaxOn hne cx
  obtain ⟨s0,st,d0,a0,kd,_⟩ := geometry (hb.trans_le hi.1.1) (hl.trans_le hi.2.2.1) ht (hend i hi)
  refine ⟨low i,high j,?_,le_max_left _ _,?_⟩
  · exact lt_min s0 (lt_min (sub_pos.mpr st) (lt_min d0 (lt_min a0 kd)))
  · intro p hp
    have lo := hiMin hp
    have up := hjMax hp
    change low i ≤ min (root p) (min (T-root p) (min (cur p) (min (val p) (p.2.1+cur p)))) at lo
    simp only [le_min_iff] at lo
    change max 1 (max (cur p) (val p)) ≤ high j at up
    simp only [max_le_iff] at up
    exact ⟨lo.1,by linarith [lo.2.1],lo.2.2.1,up.2.1,lo.2.2.2.1,up.2.2,lo.2.2.2.2⟩

end GTAll.CubicFold
