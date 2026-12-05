import GTAll.CubicSplit

namespace GTAll.CubicFold
open Set Filter
open scoped Topology

/-- The eventual local cubic fold, with the band's c,M chosen before every
    varying parameter, response, perturbation, and index filter. The final
    epsilon statement is the relative 1+o(1) formula for both signed roots. -/
theorem cubic_fold (B₀ B₁ K₀ L₀ L₁ T C : ℝ) (hb : 0 < B₀) (hl : 0 < L₀)
    (hT : 0 < T) (hne : (box B₀ B₁ K₀ L₀ L₁).Nonempty)
    (hend : ∀ p ∈ box B₀ B₁ K₀ L₀ L₁, Q p.1 p.2.1 p.2.2 T < -1) :
    ∃ c M : ℝ, 0 < c ∧ 1 ≤ M ∧
    ∀ {ι : Type} {l : Filter ι} (d B K L : ι → ℝ) (F : ι → ℝ → ℝ),
      Tendsto d l atTop →
      (∀ᶠ n in l, (B n,K n,L n) ∈ box B₀ B₁ K₀ L₀ L₁ ∧ Data T (d n) (B n) (K n) (L n) C (F n)) →
      (∀ᶠ n in l, ∃ s, Certificate c M T (d n) (B n) (K n) (L n) (F n) s) ∧
      (∀ γ : ℝ, 0 < γ → γ < 1 → ∀ e : ι → ℝ, Tendsto (fun n => |e n| *(d n)^3) l (𝓝 0) →
        ∀ᶠ n in l, ∀ s, Certificate c M T (d n) (B n) (K n) (L n) (F n) s →
          (∀ z ∈ I T (d n), γ*c/(8*(d n)^3) ≤ drift (F n) ((1+γ)*barrier (F n) s+e n) z) ∧
          drift (F n) ((1-γ)*barrier (F n) s+e n) s ≤ -(γ*c/(8*(d n)^3))) ∧
      (∀ u : ι → ℝ, (∀ᶠ n in l, u n < 0) → Tendsto (fun n => |u n| *(d n)^3) l (𝓝 0) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ s, Certificate c M T (d n) (B n) (K n) (L n) (F n) s →
          ∃ a b, Split T (d n) (F n) s (u n) ε a b) := by
  obtain ⟨c,M,hc,hM,main⟩ := uniform_centers B₀ B₁ K₀ L₀ L₁ T C hb hl hT hne hend
  refine ⟨c,M,hc,hM,?_⟩
  intro ι l d B K L F lim dat
  refine ⟨main d B K L F lim dat,?_,?_⟩
  · intro γ hg _ e he
    filter_upwards [dat,he.eventually_lt_const (show 0 < γ*c/4 by positivity)] with n hd small
    intro s hs
    have dpos := hd.2.dpos
    have dm := pow_pos dpos 3
    have err : |e n| ≤ γ*c*((d n)^3)⁻¹/4 := by
      rw [show γ*c*((d n)^3)⁻¹/4 = (γ*c/4)/(d n)^3 by ring,le_div_iff₀ dm]
      exact small.le
    have lower : c*(((d n)^3)⁻¹)/2 ≤ barrier (F n) s := by simpa only [div_eq_mul_inv] using hs.seed_low
    have mx (z : ℝ) (hz : z ∈ I T (d n)) : barrier (F n) z ≤ barrier (F n) s := by
      rcases eq_or_ne z s with rfl|hn
      · exact le_rfl
      · exact (hs.peak.maximum z hz hn).le
    have hh := perturbed_margins (inv_pos.mpr dm) hc hg
      (show s ∈ I T (d n) from ⟨hs.peak.interior.1.le,hs.peak.interior.2.le⟩)
      (fun x hx => (hs.response x hx).2.2) mx lower err
    convert hh using 3 <;> ring
  · intro u hu ulim ε hε
    let q := min ε (1/2)
    let η := min (c/8) (c*q/(64*M))
    have hM0 : 0 < M := by linarith
    have hq : 0 < q := lt_min hε (by norm_num)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have ht : Tendsto (fun n => 8/c*(|u n| *(d n)^3)) l (𝓝 0) := by
      simpa only [mul_zero] using ulim.const_mul (8/c)
    have hinv := tendsto_inv_atTop_zero.comp lim
    have hf : Tendsto (fun n => 4*M/(d n)^2) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using (hinv.pow 2).const_mul (4*M)
    have hc' : Tendsto (fun n => 2*M/d n) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (2*M)
    filter_upwards [dat,hu,ht.eventually_lt_const (sq_pos_of_pos hη),
      hf.eventually_lt_const (show 0 < q/8 by positivity),
      hc'.eventually_lt_const (show 0 < c*q/32 by positivity)] with n hd hn small ff cc
    intro s H
    obtain ⟨hw,wb⟩ := width_control hd.2 H hc hn
    have dw : (d n)^2*width T (d n) (F n) s (u n) < η :=
      lt_of_not_ge (fun hn' => (not_lt_of_ge (sq_le_sq' (by linarith [hη]) hn')) (wb.trans_lt small))
    have room : 2*((d n)^2*width T (d n) (F n) s (u n)) < c/2 := by
      linarith [min_le_left (c/8) (c*q/(64*M))]
    have eta_le : η*(64*M) ≤ c*q := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have near : 2*M/d n+2*M*((d n)^2*width T (d n) (F n) s (u n)) ≤ c/2*(q/8) := by
      nlinarith only [cc,eta_le,mul_le_mul_of_nonneg_right dw.le hM0.le]
    obtain ⟨a,b,h⟩ := split_brackets hd.2 H hc hM hn hq (min_le_right _ _) room ff.le near
    exact ⟨a,b,h.left,h.right,h.roots,h.all_roots,h.left_error.trans (min_le_left _ _),
      h.right_error.trans (min_le_left _ _)⟩

end GTAll.CubicFold
