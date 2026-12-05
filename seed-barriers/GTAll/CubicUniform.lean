import GTAll.CubicCenter
import GTAll.CubicDrift

namespace GTAll.CubicFold
open Set Filter
open scoped Topology

/-- One constant pair c,M for a whole band, including the estimates needed
    on smaller scales around the maximum. -/
structure Certificate (c M T d B K L : ℝ) (F : ℝ → ℝ) (s : ℝ) : Prop where
  peak : Peak T d B K L F s
  root_band : c ≤ S B K L ∧ S B K L ≤ T-c
  D_band : c ≤ D B K L ∧ D B K L ≤ M
  A_band : c ≤ A B K L ∧ A B K L ≤ M
  L_band : 0 < L ∧ L ≤ M
  center_error : |d^2*s-S B K L| ≤ M/d
  height_error : |d^3*barrier F s-A B K L| ≤ M/d
  curvature_error : |der 2 T d F s/d-D B K L| ≤ M/d
  response : ∀ z ∈ I T d, 0 ≤ F z ∧ F z ≤ M/d^2 ∧ 1/2 ≤ 1-F z
  local_curvature : ∀ z ∈ I T d, |der 2 T d F z/d-(K+L*(d^2*z))| ≤ M/d
  left_gap : c/2 ≤ d^2*s
  right_gap : d^2*s ≤ T-c/2
  seed_low : c/d^3/2 ≤ barrier F s
  seed_high : barrier F s ≤ 1/2
  curvature_low : c*d/2 ≤ der 2 T d F s
  contact : drift F (barrier F s) s = 0 ∧ der 1 T d (drift F (barrier F s)) s = 0 ∧
    der 2 T d (drift F (barrier F s)) s = (1-barrier F s)*der 2 T d F s ∧
    0 < der 2 T d (drift F (barrier F s)) s

/-- Banded uniformity is outside the choice of index type, filter, and response family. -/
theorem uniform_centers (B₀ B₁ K₀ L₀ L₁ T C : ℝ) (hb : 0 < B₀) (hl : 0 < L₀)
    (ht : 0 < T) (hne : (box B₀ B₁ K₀ L₀ L₁).Nonempty)
    (hend : ∀ p ∈ box B₀ B₁ K₀ L₀ L₁, Q p.1 p.2.1 p.2.2 T < -1) :
    ∃ c M : ℝ, 0 < c ∧ 1 ≤ M ∧
    ∀ {ι : Type} {l : Filter ι} (d B K L : ι → ℝ) (F : ι → ℝ → ℝ),
      Tendsto d l atTop →
      (∀ᶠ n in l, (B n,K n,L n) ∈ box B₀ B₁ K₀ L₀ L₁ ∧ Data T (d n) (B n) (K n) (L n) C (F n)) →
      ∀ᶠ n in l, ∃ s, Certificate c M T (d n) (B n) (K n) (L n) (F n) s := by
  obtain ⟨c,U,hc,hU,geo⟩ := uniform_geometry hb hl ht hne hend
  obtain ⟨W,hW,hTW,hLW,h4,h3,h2,env⟩ := profile_cap (B₀ := B₀) (B₁ := B₁)
    (K₀ := K₀) (L₀ := L₀) (L₁ := L₁) (T := T) (C := C)
  let X := 20*W^2/c
  let E := 10*W^2
  let Y := W+W*X
  let M := max U (max (3*W) (max X (max E Y)))
  have bounds : U ≤ M ∧ 3*W ≤ M ∧ X ≤ M ∧ E ≤ M ∧ Y ≤ M := by
    have a : max U (max (3*W) (max X (max E Y))) ≤ M := le_rfl
    simpa only [max_le_iff] using a
  have hM := hU.trans bounds.1
  have wM : W ≤ M := by linarith [bounds.2.1]
  refine ⟨c,M,hc,hM,?_⟩
  intro ι l d B K L F lim dat
  have invLim := tendsto_inv_atTop_zero.comp lim
  have small (a b : ℝ) (hb : 0 < b) : ∀ᶠ n in l, a/d n < b := by
    have lim' : Tendsto (fun n => a/d n) l (𝓝 0) := by simpa [div_eq_mul_inv] using invLim.const_mul a
    exact lim'.eventually_lt_const hb
  filter_upwards [dat,lim.eventually_ge_atTop (6*W),small M 1 zero_lt_one,
    small M (c/2) (by positivity),lim.eventually_ge_atTop (2*T+1),
    lim.eventually_ge_atTop (4*M+2)] with n dat hdMax err1 errC boundT boundM
  rcases dat with ⟨band,h⟩
  let p : Params := (B n,K n,L n)
  have hdn := h.dpos
  have d1 : (1:ℝ) ≤ d n := by linarith
  have d2 : d n ≤ (d n)^2 := by nlinarith only [mul_nonneg hdn.le (sub_nonneg.mpr d1)]
  have d3 : d n ≤ (d n)^3 := by nlinarith only [d2,mul_nonneg (sq_nonneg (d n)) (sub_nonneg.mpr d1)]
  have hR : T/(d n)^2 < 1 := (div_lt_one (sq_pos_of_pos hdn)).mpr (by linarith)
  have bpos := hb.trans_le band.1.1
  have lpos := hl.trans_le band.2.2.1
  obtain ⟨slo,shi,dlo,dhi,alo,ahi,klo⟩ := geo p band
  have full {x : ℝ} (hx : x ∈ Icc 0 T) := profiles h hW hTW hdMax h4 h3 h2 hx
    (env p band x hx).1 (env p band x hx).2
  have divM {v : ℝ} (hv : v ≤ M) := div_le_div_of_nonneg_right hv hdn.le
  obtain ⟨s,pk,loc,hei,cur⟩ := center h bpos lpos (hend p band) hc dlo klo
    (band.2.2.2.trans hLW) hR ((divM bounds.2.2.2.1).trans_lt err1)
    ((divM bounds.2.2.2.2).trans_lt errC)
    (fun x hx => ⟨(full hx).1,(full hx).2.2⟩)
  have mem : s ∈ I T (d n) := ⟨pk.interior.1.le,pk.interior.2.le⟩
  have nrm {z : ℝ} (hz : z ∈ I T (d n)) : (d n)^2*z ∈ Icc 0 T :=
    ⟨mul_nonneg (sq_nonneg _) hz.1,by simpa [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hdn)).mp hz.2⟩
  have nrm_inv (z : ℝ) : (d n)^2*z/(d n)^2=z := by field_simp
  have resp (z : ℝ) (hz : z ∈ I T (d n)) : 0 ≤ F n z ∧ F n z ≤ M/(d n)^2 ∧ 1/2 ≤ 1-F n z := by
    have f := full (nrm hz)
    rw [nrm_inv] at f
    exact ⟨h.zero ▸ h.monotone (show 0 ∈ I T (d n) from ⟨le_rfl,div_nonneg ht.le (sq_nonneg _)⟩) hz hz.1,
      (le_abs_self _).trans (f.2.1.trans (div_le_div_of_nonneg_right bounds.2.1 (sq_nonneg _))),f.1⟩
  have lc (z : ℝ) (hz : z ∈ I T (d n)) : |der 2 T (d n) (F n) z/d n-
      (K n+L n*((d n)^2*z))| ≤ M/d n := by
    have hh := (full (nrm hz)).2.2.2.2; rw [nrm_inv] at hh
    exact hh.trans (divM wM)
  have cl := loc.trans (divM bounds.2.2.1)
  have ch := hei.trans (divM bounds.2.2.2.1)
  have cc := cur.trans (divM bounds.2.2.2.2)
  have curlo : c*d n/2 ≤ der 2 T (d n) (F n) s := by
    have hq : c/2 ≤ der 2 T (d n) (F n) s/d n := by linarith [(abs_le.mp cc).1]
    linarith only [(le_div_iff₀ hdn).mp hq]
  have heightLo : c/(d n)^3/2 ≤ barrier (F n) s := by
    have hq : c/2 ≤ (d n)^3*barrier (F n) s := by linarith [(abs_le.mp ch).1]
    have tmp := (div_le_iff₀' (pow_pos hdn 3)).mpr hq
    convert tmp using 1; ring
  have heightHi : barrier (F n) s ≤ 1/2 := by
    have hq := (abs_le.mp ch).2
    have hh : (d n)^3*barrier (F n) s ≤ (d n)^3*(1/2) := by linarith [ahi,bounds.1]
    exact (mul_le_mul_left (pow_pos hdn 3)).mp hh
  have dj := double_zero h mem (pk.interior.2.trans hR) (by linarith [(resp s mem).2.2]) pk.stationary
    (lt_of_lt_of_le (by positivity) curlo)
  refine ⟨s,pk,⟨slo,shi⟩,⟨dlo,dhi.trans bounds.1⟩,⟨alo,ahi.trans bounds.1⟩,
    ⟨lpos,band.2.2.2.trans (hLW.trans wM)⟩,cl,ch,cc,resp,lc,?_,?_,heightLo,heightHi,curlo,dj.2⟩
  · linarith [(abs_le.mp cl).1]
  · linarith [(abs_le.mp cl).2]

end GTAll.CubicFold
