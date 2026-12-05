import GTAll.PrescribedBarrier
import GTAll.PrescribedTail

namespace GTAll.Prescribed
open Set Filter
open scoped Topology

private theorem rates {k d K b : ℝ} (hk : 0 < k) (hd : 1 ≤ d) (hK : k*d^2 ≤ K) (hb : 0 ≤ b) :
    d*(b/K) ≤ b/(k*d) ∧ b/K+64*d^3*(b/K)/K ≤ (1/k+64/k^2)*b/d := by
  have dp : 0 < d := by linarith
  have kp := mul_pos hk (sq_pos_of_pos dp)
  have Kp := kp.trans_le hK
  have r := div_le_div_of_nonneg_left hb kp hK
  have r1 : d*(b/K) ≤ b/(k*d) := by
    convert mul_le_mul_of_nonneg_left r dp.le using 1; field_simp; ring
  have r2 : b/K ≤ b/(k*d) := by
    exact (le_mul_of_one_le_left (div_nonneg hb Kp.le) hd).trans r1
  have e : 64*d^3*(b/K)/K ≤ 64/k^2*b/d := by
    have e0 := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 64*d^3)
    have e1 := div_le_div₀ (by positivity : 0 ≤ 64*d^3*(b/(k*d^2))) e0 kp hK
    convert e1 using 1; field_simp; ring
  refine ⟨r1,?_⟩
  calc _ ≤ _ := add_le_add r2 e
       _ = _ := by ring

/-- The entire prescribed-degree barrier lemma. Constants are fixed before the
    mean degree, the length and entries of the list, and the threshold law.
    The statement atTop on real d is a single uniform large-d threshold. -/
theorem prescribed_barrier (c C q β : ℝ) (hq : 0 < q) (hβ : 0 < β) (hβq : β < q) (hβ1 : β < 1) :
    ∃ ε m k₀ D E : ℝ, 0 < ε ∧ 0 < m ∧ 0 < k₀ ∧ 0 < D ∧ 0 < E ∧
    ∀ᶠ d : ℝ in atTop, ∀ {ι : Type} [Fintype ι] [Nonempty ι] (degree : ι → ℕ) (g : ℕ → ℝ),
      ListData c C q d degree g →
      let F := response degree d g
      let b := b degree d g
      let K := K degree d g
      k₀*d^2 ≤ K ∧ K ≤ 4*d^2 ∧ |b| ≤ D/d ∧
      (∀ z ∈ Icc 0 (ε/d), K/2 ≤ iteratedDeriv 2 F z ∧ iteratedDeriv 2 F z ≤ 3*K/2) ∧
      (∀ z ∈ Icc (ε/d) β, m ≤ F z-z) ∧
      (∀ z ∈ Icc 0 (ε/d), 8*max b 0/K ≤ z → K*z^2/8 ≤ F z-z) ∧
      ∃ s, Barrier β (ε/d) b K F s ∧ (0 < b →
        |s/(b/K)-1| ≤ E*(b/d) ∧ |GTAll.barrier F s/(b^2/(2*K))-1| ≤ E*(b/d)) := by
  let ε := q/4096
  let k := q/32
  let D := |c|+1+C^2+|c| *(C^2+1)
  let A := 1/k+64/k^2
  have ep : 0 < ε := by dsimp [ε]; positivity
  have kp : 0 < k := by dsimp [k]; positivity
  have Dp : 0 < D := by dsimp [D]; positivity
  have Ap : 0 < A := by dsimp [A]; positivity
  obtain ⟨m,d₀,mp,tail⟩ := tail_gap (c := c) (C := C) hq hβq hβ1.le ep
  refine ⟨ε,m,k,D,9000*A,ep,mp,kp,Dp,by positivity,?_⟩
  have invlim := (tendsto_inv_atTop_zero : Tendsto (fun d : ℝ => d⁻¹) atTop (𝓝 0))
  have small (b : ℝ) (j : ℕ) (hj : j ≠ 0) (a : ℝ) (ha : 0 < a) :
      ∀ᶠ d : ℝ in atTop, b/d^j < a := by
    have ll : Tendsto (fun d : ℝ => b/d^j) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,inv_pow,zero_pow hj,mul_zero] using (invlim.pow j).const_mul b
    exact ll.eventually_lt_const ha
  have masslim : Tendsto (fun d : ℝ => (1-c/d)/d) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℝ)) |>.sub (invlim.const_mul c)).mul invlim
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop d₀,eventually_ge_atTop ((2*C)^2),
    small ε 1 (by decide) β hβ,small D 1 (by decide) 1 zero_lt_one,
    small (2*D/k) 2 (by decide) ε ep,small (A*D) 2 (by decide) (1/20000) (by norm_num),
    small ε 1 (by decide) (1/2) (by norm_num),
    masslim.eventually_lt_const (show 0 < q/2 by positivity)] with d hd dLarge sq regIn bsmall domain tiny hR half
  simp only [pow_one] at regIn bsmall hR
  intro ι _ _ degree g model
  dsimp only
  let F := response degree d g
  let b₁ := b degree d g
  let K₁ := K degree d g
  have dp : 0 < d := by linarith
  have reg : C*Real.sqrt d ≤ d/2 := by
    have sq' := Real.sqrt_le_sqrt sq
    rw [Real.sqrt_sq_eq_abs] at sq'
    have ss := mul_le_mul_of_nonneg_right ((le_abs_self (2*C)).trans sq') (Real.sqrt_nonneg d)
    nlinarith only [ss,Real.sq_sqrt dp.le]
  obtain ⟨loQ,hi,bb,M3⟩ := coefficient_bounds model hq hd reg half.le
  have lo : k*d^2 ≤ K₁ := by dsimp [k,K₁]; linarith only [loQ]
  change |b₁| ≤ D/d at bb
  have Kp := (mul_pos kp (sq_pos_of_pos dp)).trans_le lo
  have Rpos := div_pos ep dp
  have sm := response_smooth degree d g 3
  have jj := response_jets model
  have f1 : deriv F 0=1-b₁ := by simpa only [iteratedDeriv_one] using jj.1
  have prop := probability_properties dp model.exact_mean model.positive model.zero model.bounded model.monotone
  have cur := curvature_strip dp (q := q) loQ sm jj.2 M3 (ε := ε) le_rfl (show ε/d ≤ 1 by linarith)
  have endpts := tail degree d g dLarge model reg
  have range (z : ℝ) (hz : z ∈ Icc 0 β) : F z ∈ Ico (0:ℝ) 1 :=
    ⟨prop.1 ▸ prop.2.1 (show 0 ∈ Icc (0:ℝ) 1 by norm_num) ⟨hz.1,hz.2.trans hβ1.le⟩ hz.1,
      prop.2.2 z ⟨hz.1,hz.2.trans_lt hβ1⟩⟩
  have rate := rates kp (by linarith : 1 ≤ d) lo (abs_nonneg b₁)
  have rbound : 2*(b₁/K₁)<ε/d := by
    apply (lt_div_iff₀ dp).mpr
    have t := div_le_div_of_nonneg_right bb (mul_nonneg kp.le dp.le)
    have a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self b₁) Kp.le) dp.le
    calc
      _ ≤ 2*(D/d/(k*d)) := by linarith only [a,rate.1,t]
      _ = (2*D/k)/d^2 := by ring
      _ < _ := domain
  have ebound : b₁/K₁+64*d^3*(b₁/K₁)/K₁ < 1/20000 := by
    have a := div_le_div_of_nonneg_right (le_abs_self b₁) Kp.le
    have bnd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 64*d^3)) Kp.le
    calc
      _ ≤ |b₁|/K₁+64*d^3*(|b₁|/K₁)/K₁ := add_le_add a bnd
      _ ≤ A*|b₁|/d := rate.2
      _ ≤ A*(D/d)/d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bb Ap.le) dp.le
      _ = (A*D)/d^2 := by ring
      _ < _ := tiny
  obtain ⟨s,H,err⟩ := accessible_barrier sm prop.1 f1 jj.2
    (fun z hz => M3 z ⟨hz.1,hz.2.trans (by linarith : ε/d ≤ 1)⟩) (by positivity) cur
    Rpos hR.le regIn.le range Kp mp endpts ((le_abs_self b₁).trans_lt (bb.trans_lt bsmall))
    rbound ebound
  refine ⟨lo,hi,bb,cur,endpts,early_drift sm prop.1 f1 Kp Rpos.le cur,s,H,?_⟩
  intro hb
  have v := (rates kp (by linarith : 1 ≤ d) lo hb.le).2
  have t := mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 9000)
  obtain ⟨u,w⟩ := err hb
  have upper : 9000*(b₁/K₁+64*d^3*(b₁/K₁)/K₁) ≤ 9000*A*(b₁/d) := by
    convert t using 1; dsimp [A,b₁]; ring
  exact ⟨u.trans upper,w.trans upper⟩

end GTAll.Prescribed
