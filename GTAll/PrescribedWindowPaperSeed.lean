import GTAll.PrescribedWindowUniformSeedProfile
import GTAll.PrescribedWindowSeedClassProfile

namespace GTAll.Clocks
open MeasureTheory Filter Topology Finset

/-- Exact bound for the number of occupied integral degree classes in a real band. -/
theorem occupied_degree_count {V : Type*} [Fintype V] (j : V → ℕ) {d B : ℝ} (bn : 0≤B)
    (width : ∀ i,|(j i:ℝ)-d|≤B) : ((univ.image j).card:ℝ)≤2*B+1 := by
  classical
  let K := univ.image j
  by_cases he : K.Nonempty
  · let lo := K.min' he
    let hi := K.max' he
    have lohi : lo≤hi := K.min'_le _ (K.max'_mem he)
    have sub : K⊆Finset.Icc lo hi := fun k hk => Finset.mem_Icc.mpr ⟨K.min'_le k hk,K.le_max' k hk⟩
    have size := card_le_card sub
    rw [Nat.card_Icc] at size
    have c : K.card+lo≤hi+1 := by omega
    have realc : (K.card:ℝ)+lo≤hi+1 := by exact_mod_cast c
    obtain ⟨v,_,vl⟩ := mem_image.mp (K.min'_mem he)
    obtain ⟨w,_,wh⟩ := mem_image.mp (K.max'_mem he)
    have a : |(lo:ℝ)-d|≤B := by dsimp only [lo]; rw [←vl]; exact width v
    have b : |(hi:ℝ)-d|≤B := by dsimp only [hi]; rw [←wh]; exact width w
    change (K.card:ℝ)≤_
    linarith only [realc,(abs_le.mp a).1,(abs_le.mp b).2]
  · change (K.card:ℝ)≤_
    simp only [Finset.not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    linarith

/-- Deterministic seed and degree-class estimates for every list in the manuscript's growing real
degree band, before the seed sample, its size, and the time horizon are chosen. -/
theorem manuscript_seed_estimates {d : ℕ → ℝ} {c C : ℝ} (cp : 0<c) (Cn : 0≤C)
    (dg : Tendsto d atTop atTop) (j : ∀ n,Fin n → ℕ)
    (width : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*Real.sqrt (d n))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n) :
    ∀ᶠ n : ℕ in atTop,let K := univ.image (j n)
      (K.card:ℝ)≤2*C*Real.sqrt (d n)+1 ∧
      ∀ (S : Finset (Fin n)) (r : ℝ),0≤r → ∀ u∈Set.Icc 0 r,
        |inactiveProfile (j n) (fun _ => ν n) S u-meanProfile (j n) (fun _ => ν n) S.card u|≤
          2*S.card*(C*Real.sqrt (d n)+6*d n*r+4*(d n)^3*r^2) := by
  filter_upwards [width,atoms,dg.eventually_gt_atTop 0,dg.eventually_ge_atTop (C^2)] with n env atom dp thick
  have sd := Real.sqrt_nonneg (d n)
  have variance := Real.sq_sqrt dp.le
  have cs : C≤Real.sqrt (d n) := by nlinarith only [variance,thick,sd,Cn]
  have cover : C*Real.sqrt (d n)≤d n := (mul_le_mul_of_nonneg_right cs sd).trans_eq
    (by nlinarith only [variance])
  have cap (i : Fin n) : (j n i:ℝ)≤2*d n := by linarith only [cover,(abs_le.mp (env i)).2]
  have thin : (ν n).real {1}*d n≤1 := by
    rw [atom.2,div_mul_cancel₀ _ dp.ne']; exact sub_le_self _ (div_nonneg cp.le dp.le)
  constructor
  · exact (occupied_degree_count (j n) (mul_nonneg Cn sd) env).trans_eq (by ring)
  · intro S r rn
    exact deterministic_seed_profile (j n) (ν n) atom.1 S dp rn cap env thin

end GTAll.Clocks
