import GTAll.ImmutableStablePrescribed
namespace GTAll.ClockMargins
open GTAll.ERCenter GTAll.TypedMargin GTAll.Prescribed GTAll.Marks GTAll.Clocks MeasureTheory Filter Real Topology Set
open Classical

/-- Clip only the finitely many inadmissible initial budgets. The clipped
sequence agrees eventually with the paper's exact ceiling. -/
theorem stable_rounded_seed_parameters {A : ℕ → ℝ} (small : Tendsto A atTop (𝓝 0))
    (positive : ∀ᶠ n in atTop,0≤A n) {γ : ℝ} (gp : 0≤γ) :
    let a (n : ℕ) := min n ⌈(1+γ)*n*A n⌉₊
    (∀ n,a n≤n) ∧ (∀ᶠ n in atTop,a n=⌈(1+γ)*n*A n⌉₊ ∧ (1+γ)*n*A n≤a n) ∧
    Tendsto (fun n : ℕ => (a n:ℝ)/n) atTop (𝓝 0) := by
  intro a
  have lim := small.const_mul (1+γ)
  rw [mul_zero] at lim
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp nt
  have good : ∀ᶠ n : ℕ in atTop,a n=⌈(1+γ)*n*A n⌉₊ ∧ (1+γ)*n*A n≤a n := by
    filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with n h
    have z : (1+γ)*n*A n≤n := by linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) n)]
    have id := min_eq_right ((Nat.ceil_le).mpr z)
    exact ⟨id,by rw [show a n=⌈(1+γ)*n*A n⌉₊ from id];exact Nat.le_ceil _⟩
  refine ⟨fun n => min_le_left ..,good,?_⟩
  have bound := lim.add inv
  rw [add_zero] at bound
  apply squeeze_zero' (.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ bound
  filter_upwards [good,positive,eventually_gt_atTop (0:ℕ)] with n h pos hn
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ np).mpr
  rw [h.1]
  have u := (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by linarith : 0≤1+γ) np.le) pos)).le
  convert u using 1
  simp only [Function.comp_apply];field_simp;ring

theorem stable_er_center_units {d : ℕ → ℝ} {c q : ℝ} (cn : 0≤c) (qp : 0<q)
    (dg : Tendsto d atTop atTop) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (laws : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n ∧ (ν n).real {2}=q) :
    let A (n : ℕ) := c^2/(2*((ν n).real {2}-(ν n).real {1})*d n^4)
    Tendsto A atTop (𝓝 0) ∧ ∀ᶠ n in atTop,0≤A n := by
  intro A
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have band : ∀ᶠ n in atTop,q/2≤(ν n).real {2}-(ν n).real {1} ∧ 0<d n := by
    filter_upwards [laws,dg.eventually_gt_atTop 0,inv.eventually (gt_mem_nhds (half_pos qp))] with n h dp tiny
    refine ⟨?_,dp⟩;rw [h.1,h.2]
    have v := div_le_div_of_nonneg_right (sub_le_self (1:ℝ) (div_nonneg cn dp.le)) dp.le
    rw [one_div] at v;change (d n)⁻¹<q/2 at tiny;linarith only [v,tiny]
  have non : ∀ᶠ n in atTop,0≤A n := band.mono fun n h => div_nonneg (sq_nonneg c) (mul_nonneg
    (mul_nonneg (by norm_num) ((half_pos qp).le.trans h.1)) (pow_nonneg h.2.le 4))
  have lim := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ((tendsto_pow_atTop (by decide : 4≠0)).comp dg)).const_mul (c^2/q)
  rw [mul_zero] at lim
  refine ⟨squeeze_zero' non (band.mono fun n h => ?_) lim,non⟩
  have den : q*d n^4≤2*((ν n).real {2}-(ν n).real {1})*d n^4 :=
    mul_le_mul_of_nonneg_right (by linarith only [h.1]) (pow_nonneg h.2.le _)
  apply (div_le_div_of_nonneg_left (sq_nonneg c) (mul_pos qp (pow_pos h.2 _)) den).trans_eq
  dsimp;ring

theorem stable_list_center_units {c q C ξ : ℝ} (cp : 0<c) (qp : 0<q) (xp : 0<ξ)
    (d : ℕ → ℝ) (dg : Tendsto d atTop atTop) (j : ∀ n,Fin n → ℕ)
    (avg : ∀ᶠ n in atTop,mean (fun i => (j n i:ℝ))=d n)
    (deg : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (margin : ∀ᶠ n in atTop,ξ≤c+1-mean (fun i => ((j n i:ℝ)-d n)^2)/d n)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (laws : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let A n := stableListCenter (j n) (ν n) c (d n)
    Tendsto A atTop (𝓝 0) ∧ ∀ᶠ n in atTop,0≤A n := by
  intro A
  let D := ((|c|+1+C^2)+|c| *(C^2+1))^2/(2*(q/32))
  have both : ∀ᶠ n in atTop,0≤A n ∧ A n≤D/(d n)^4 := by
    filter_upwards [dg.eventually (iid_bands c C q ξ cp qp xp),dg.eventually_gt_atTop 0,
      avg,deg,margin,laws,eventually_gt_atTop (0:ℕ)] with n b dp av env hv law hn
    obtain ⟨eb,eK,bb⟩ := b n hn (j n) (ν n) av env law.1 law.2.1 law.2.2 hv
    have z := seed_scale bb dp (half_pos xp) (by positivity)
    rw [eb,eK] at z
    exact ⟨(by apply LE.le.trans _ z.1;positivity),z.2.1⟩
  have lim := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp ((tendsto_pow_atTop (by decide : 4≠0)).comp dg)).const_mul D
  rw [mul_zero] at lim
  exact ⟨squeeze_zero' (both.mono fun _ h => h.1) (by simpa only [one_div,div_eq_mul_inv,Function.comp_apply] using both.mono (fun _ h => h.2)) lim,
    both.mono fun _ h => h.1⟩
end GTAll.ClockMargins
