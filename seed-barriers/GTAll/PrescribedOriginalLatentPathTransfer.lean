import GTAll.PrescribedLatentPathError
import GTAll.PrescribedOriginalBrownianSurvivalWalls
namespace GTAll.Prescribed
open Set Finset Filter Topology Real MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.ClockMargins GTAll.ERCenter

/-- Uniform over all exact seed identities, the error between the two
actual row paths is small in outer probability on the entire compact. -/
theorem original_latent_path_error_vanishes (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ) (a : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (k : ℕ → ℕ)
    (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i))) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^4/n) atTop (𝓝 0))
    (deg : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (R x ℓ : ℝ) (rp : 0<R) :
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let b' n := b (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let P n := Measure.pi (fun i => clockRowLaw (j n i) (ν n))
    let Y n (S : Finset (Fin n)) (w : ∀ i,(Fin (j n i) → ℝ) × ℕ) (s : ℝ) :=
      ordinaryField (j n) S (ν n) (s*u n) w/(d n*U n)+(x-ℓ*s+s^2/2)
    let F n (S : Finset (Fin n)) (w : ∀ i,(Fin (j n i) → ℝ) × ℕ) (s : ℝ) :=
      ((endCount (k n):ℝ)*exp (-2*(s*u n))-∑ i,nonseedRow (j n) S (s*u n) i (w i))/(d n*U n)
    Tendsto (fun n => ((a n).val:ℝ)/U n) atTop (𝓝 x) → Tendsto (fun n => b' n*U n) atTop (𝓝 ℓ) →
    ∀ ε>0,∀ η>0,∀ᶠ n in atTop,∀ S : Finset (Fin n),S.card=(a n).val →
      (P n).real {w | ∃ s∈Icc 0 R,3*ε≤|F n S w s-Y n S w s|}<η := by
  intro A b' U u P Y F height slope ε ep η ηp
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,deg,atoms,eventually_gt_atTop (0:ℕ)] with n h dd aa nz
    have out := h n nz (j n) dd.1 dd.2.1 dd.2.2 (ν n) aa.1 aa.2.1 aa.2.2
    exact ⟨out.1,out.2.1⟩
  let X := x+1
  have rates := compact_brownian_physical_error_rates (C:=|C|) (X:=X) (R:=R) d A lp ep dg sparse coef
  have du := original_brownian_drift_on_compact c C q qp j d ν k idx dg sparse deg atoms (fun n => (a n).val)
    R x ℓ rp.le height slope ε ep
  have below : x<X := lt_add_one _
  filter_upwards [deg,atoms,coef,du,height.eventually (gt_mem_nhds below),dg.eventually_gt_atTop 0,
    dg.eventually_ge_atTop (C^2),eventually_gt_atTop (0:ℕ),rates.2.2.eventually (gt_mem_nhds ep),
    rates.2.1.eventually (gt_mem_nhds ηp)] with n dd aa cc drift room dp thick nz seed err
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have un := brownian_units np ((mul_pos lp (sq_pos_of_pos dp)).trans_le cc.1)
  have ax := (div_lt_iff₀ un.1).mp room
  have wd (i) : |(j n i:ℝ)-d n|≤|C| * sqrt (d n) :=
    (dd.2.2 i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _))
  have cg := sqrt_le_sqrt thick
  rw [sqrt_sq_eq_abs] at cg
  have band := (mul_le_mul_of_nonneg_right cg (sqrt_nonneg _)).trans_eq (mul_self_sqrt dp.le)
  have maxj (i) : (j n i:ℝ)≤2*d n := by linarith only [(abs_le.mp (wd i)).2,band]
  have thin : (ν n).real {1}*d n≤1 := by
    rw [aa.2.1,div_mul_cancel₀ _ dp.ne']; exact sub_le_self _ (div_nonneg cp.le dp.le)
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,dd.1 i⟩⟩⟩
  let r := R*u n
  have rr : 0≤r := mul_nonneg rp.le un.2.1.le
  let D := |C| * sqrt (d n)+6*d n*r+4*(d n)^3*r^2
  have Dn : 0≤D := by dsimp only [D]; positivity
  have sm : 2*((a n).val:ℝ)*D/(d n*U n)<ε :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ax.le (by norm_num : (0:ℝ)≤2)) Dn)
      (mul_pos dp un.1).le) (by simpa only [mul_assoc,D,r,U,u] using seed)
  intro S hS
  have paid := latent_numerator_path_error (k:=k n) (j n) (ν n) aa.1 S dp maxj wd thin rp.le un.2.1
    (mul_pos dp un.1) ep (fun s => x-ℓ*s+s^2/2) (hS.symm ▸ sm) (hS.symm ▸ drift)
  exact paid.trans_lt err
end GTAll.Prescribed
