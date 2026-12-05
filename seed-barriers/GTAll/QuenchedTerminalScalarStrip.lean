import GTAll.QuenchedFullTapeTerminalDisagreement
import GTAll.DeadlineMaskRates
namespace GTAll.Quenched
open Set Filter MeasureTheory Real Topology
open scoped symmDiff

/-- One actual trial: compare its terminal event first to the signed unrestricted
reference and then to the scalar with the deterministic center. -/
theorem terminal_scalar_disagreement_strip {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Set Ω) (D X : Ω → ℝ) (z x u : ℝ) :
    P.real (T ∆ {ω | -x<X ω})≤P.real (T ∆ {ω | -z<D ω})+
      P.real {ω | u≤|X ω-D ω|}+P.real {ω | |z+D ω|≤|z-x|+u} := by
  let R := {ω | -z<D ω}
  let Y := {ω | -x<X ω}
  let far := {ω | u≤|X ω-D ω|}
  let strip := {ω | |z+D ω|≤|z-x|+u}
  have cover : T ∆ Y⊆((T ∆ R)∪far)∪strip := by
    intro ω h
    by_contra no
    have differ : ¬ω∈T ∆ R := fun a => no (Or.inl (Or.inl a))
    have same : (ω∈T ↔ ω∈R) := by
      constructor
      · intro ht; by_contra hr; exact differ (Or.inl ⟨ht,hr⟩)
      · intro hr; by_contra ht; exact differ (Or.inr ⟨hr,ht⟩)
    have close : |X ω-D ω|<u := lt_of_not_ge (fun ht => no (Or.inl (Or.inr ht)))
    have away : |z-x|+u < abs (z+D ω) := lt_of_not_ge (fun ht => no (Or.inr ht))
    have shift : abs ((x+X ω)-(z+D ω)) < abs (z-x)+u := by
      rw [show (x+X ω)-(z+D ω)=(x-z)+(X ω-D ω) by ring]
      exact (abs_add_le ..).trans_lt (by simpa only [abs_sub_comm x z] using add_lt_add_left close |x-z|)
    rcases h with ⟨ht,hy⟩|⟨hy,ht⟩
    · have hr := same.mp ht
      change -z<D ω at hr
      change ¬ -x<X ω at hy
      rw [abs_of_pos (by linarith only [hr] : 0<z+D ω)] at away
      linarith only [(abs_lt.mp shift).1,away,le_of_not_gt hy]
    · have hr := mt same.mpr ht
      change ¬ -z<D ω at hr
      change -x<X ω at hy
      rw [abs_of_nonpos (by linarith only [le_of_not_gt hr] : z+D ω≤0)] at away
      linarith only [(abs_lt.mp shift).2,away,hy]
  exact (measureReal_mono cover).trans ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _))

/-- A deterministic scalar tolerance tending to zero pays the printed
one-copy tail with the same degree regime and no diagonal extraction. -/
theorem explicit_scalar_bridge_tolerance {d : ℕ → ℝ} (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    let s (n : ℕ) := 1/log n+log n/d n
    let u (n : ℕ) := sqrt (s n)
    let β (n : ℕ) := 1/(log n)^2+(log n)^2/(d n)^2
    Tendsto u atTop (𝓝 0) ∧ (∀ᶠ n in atTop,0<u n) ∧ Tendsto (fun n => β n/(u n)^2) atTop (𝓝 0) := by
  intro s u β
  have logl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have r := (deadline_mask_small_terms 1 pos lower upper).1
  simp only [pow_one] at r
  have small : Tendsto s atTop (𝓝 0) := by simpa only [s,one_div,zero_add,Function.comp_apply] using (tendsto_inv_atTop_zero.comp logl).add r
  have lp := logl.eventually_gt_atTop 0
  have sp : ∀ᶠ n in atTop,0<s n := by
    filter_upwards [lp,pos] with n l dn
    exact add_pos (one_div_pos.mpr l) (div_pos l dn)
  refine ⟨by simpa only [u,sqrt_zero] using (continuous_sqrt.tendsto 0).comp small,sp.mono (fun _ h => sqrt_pos.mpr h),?_⟩
  apply squeeze_zero' (.of_forall (fun n => div_nonneg (add_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (div_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _))) _ small
  filter_upwards [sp,lp,pos] with n hn l dn
  rw [show (u n)^2=s n from Real.sq_sqrt hn.le]
  apply (div_le_iff₀ hn).mpr
  dsimp only [β,s]
  rw [show 1/(log n)^2=(1/log n)^2 by ring,←div_pow]
  change 0 < log (n:ℝ) at l
  have aux (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : a^2+b^2≤(a+b)*(a+b) := by nlinarith only [mul_nonneg ha hb]
  exact aux _ _ (one_div_nonneg.mpr l.le) (div_nonneg l.le dn.le)
end GTAll.Quenched
