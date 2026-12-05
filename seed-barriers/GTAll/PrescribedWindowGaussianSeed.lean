import GTAll.PrescribedWindowPaperSeed
import GTAll.PrescribedWindowGaussianScales

namespace GTAll.Clocks
open MeasureTheory Finset Filter Topology
local instance gaussianSeedPriceSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance gaussianSeedPriceDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- At a bounded exact seed coordinate, the budget costs at most a constant
multiple of nt_b b, using the actual barrier ratio and n t_b b² → ∞. -/
theorem gaussian_seed_budget {b t α : ℕ → ℝ} (a : ℕ → ℕ) (X : ℝ)
    (pos : ∀ᶠ n in atTop,0<b n ∧ 0<t n)
    (scale : Tendsto (fun n : ℕ => n*t n*(b n)^2) atTop atTop)
    (center : Tendsto (fun n => α n/(b n*t n/2)) atTop (𝓝 1))
    (coord : ∀ᶠ n : ℕ in atTop,|((a n:ℝ)-n*α n)/Real.sqrt (n*t n)|≤X) :
    ∀ᶠ n : ℕ in atTop,(a n:ℝ)≤(1+|X|)*((n:ℝ)*t n)*b n := by
  filter_upwards [pos,scale.eventually_ge_atTop 1,center.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    coord,eventually_gt_atTop (0:ℕ)] with n bp big lim co nz
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have nt := mul_pos np bp.2
  let w := Real.sqrt ((n:ℝ)*t n)
  have wp : 0<w := Real.sqrt_pos.mpr nt
  have w2 : w^2=n*t n := Real.sq_sqrt nt.le
  have bw : 1≤b n*w := by
    have sq : 1≤(b n*w)^2 := by rw [mul_pow,w2]; linarith only [big]
    nlinarith only [sq,mul_nonneg bp.1.le wp.le]
  have wcap : w≤((n:ℝ)*t n)*b n := by
    have mul := mul_le_mul_of_nonneg_right bw wp.le
    calc w=1*w := by ring
         _ ≤ _ := mul
         _ = _ := by rw [←w2]; ring
  have am : α n≤b n*t n := by
    have m := (div_lt_iff₀ (half_pos (mul_pos bp.1 bp.2))).mp lim
    linarith only [m]
  have bound := (div_le_iff₀ wp).mp (abs_le.mp co).2
  have mx := mul_le_mul (le_abs_self X) wcap wp.le (abs_nonneg X)
  nlinarith only [bound,mx,mul_le_mul_of_nonneg_left am np.le]

noncomputable def gaussianSeedMaximumMoment {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (a : ℕ) (ha : a≤Fintype.card (Fin n)) (r : ℝ) :=
  ∫ S : Finset (Fin n),⨆ t : Set.Icc (0:ℝ) r,
     |inactiveProfile j (fun _ => ν) S t.val-meanProfile j (fun _ => ν) a t.val|^2 ∂seeds a ha

/-- Physical seed contribution to the supremum tends to zero in Gaussian
units, for arbitrary nonnegative clock horizons and the exact uniform sample. -/
theorem gaussian_seed_maximum_vanishes {d b t α : ℕ → ℝ} {C D : ℝ} (Cn : 0≤C)
    (dg : Tendsto d atTop atTop) (j : ∀ n,Fin n → ℕ)
    (width : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*Real.sqrt (d n))
    (caps : ∀ᶠ n in atTop,∀ i,(j n i:ℝ)≤2*d n)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (a : ℕ → ℕ) (ha : ∀ n,a n≤Fintype.card (Fin n))
    (r : ℕ → ℝ) (rn : ∀ᶠ n in atTop,0≤r n) (X : ℝ)
    (coef : ∀ᶠ n in atTop,0<b n ∧ 0<t n ∧ b n≤D/d n)
    (scale : Tendsto (fun n : ℕ => n*t n*(b n)^2) atTop atTop)
    (center : Tendsto (fun n => α n/(b n*t n/2)) atTop (𝓝 1))
    (coord : ∀ᶠ n : ℕ in atTop,|((a n:ℝ)-n*α n)/Real.sqrt (n*t n)|≤X) :
    Tendsto (fun n : ℕ => gaussianSeedMaximumMoment (j n) (ν n) (a n) (ha n) (r n)/(n*(d n)^2*t n)) atTop (𝓝 0) := by
  have budget := gaussian_seed_budget a X (coef.mono fun _ h => ⟨h.1,h.2.1⟩) scale center coord
  let W := 4*(2*C+1)*(1+|X|)*D
  have grow : Tendsto (fun n => Real.sqrt (d n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [dg.eventually_ge_atTop ((|A|+1)^2)] with n dn
    have h := Real.sqrt_le_sqrt dn
    rw [Real.sqrt_sq (by positivity)] at h
    linarith only [h,le_abs_self A]
  have small := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp grow).const_mul W
  rw [mul_zero] at small
  apply squeeze_zero' _ _ small
  · filter_upwards [coef,dg.eventually_ge_atTop 1,rn] with n z d1 rh
    apply div_nonneg _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) z.2.1.le)
    apply integral_nonneg
    intro S
    have zero : Nonempty (Set.Icc (0:ℝ) (r n)) := ⟨⟨0,le_rfl,rh⟩⟩
    letI := zero
    apply Real.iSup_nonneg
    intro u; exact sq_nonneg _
  · filter_upwards [coef,dg.eventually_ge_atTop 1,rn,caps,width,budget,eventually_gt_atTop (0:ℕ)] with n z d1 rh jc env paid nz
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have dp := zero_lt_one.trans_le d1
    let s := Real.sqrt (d n)
    have sp : 0<s := Real.sqrt_pos.mpr dp
    have s1 : 1≤s := by dsimp [s]; simpa using Real.sqrt_le_sqrt d1
    have s2 : s^2=d n := Real.sq_sqrt dp.le
    have card := occupied_degree_count (j n) (mul_nonneg Cn sp.le) env
    have classes : (((univ.image (j n)).card:ℕ):ℝ)≤(2*C+1)*s := by linarith only [card,s1]
    have k := physical_seed_class_maximum (j n) (ν n) (a n) (ha n) jc rh
    have cost := mul_le_mul classes paid (Nat.cast_nonneg _) (by positivity)
    have bcap := mul_le_mul_of_nonneg_left z.2.2 (show 0≤(2*d n)^2*((2*C+1)*s)*((1+|X|)*((n:ℝ)*t n)) by
      have := z.2.1; positivity)
    have denom : 0<(n:ℝ)*(d n)^2*t n := mul_pos (mul_pos np (sq_pos_of_pos dp)) z.2.1
    apply (div_le_iff₀ denom).mpr
    apply k.trans
    calc (2*d n)^2*((univ.image (j n)).card:ℝ)*(a n:ℝ) =
            (2*d n)^2*(((univ.image (j n)).card:ℝ)*(a n:ℝ)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left cost (sq_nonneg _)
         _ = ((2*d n)^2*((2*C+1)*s)*((1+|X|)*((n:ℝ)*t n)))*b n := by ring
         _ ≤ _ := bcap
         _ = W*s⁻¹*((n:ℝ)*(d n)^2*t n) := by
            dsimp [W]; field_simp [dp.ne',sp.ne']; rw [←s2]; ring

end GTAll.Clocks
