import GTAll.PrescribedWindowPhysicalMinimum
import GTAll.PrescribedWindowLatentLimit
import GTAll.PrescribedWindowPhysicalPenalty

namespace GTAll.Prescribed
open Filter Topology MeasureTheory Real Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins

local instance lowLimitSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance lowLimitSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The infimum over every physical instant up to u_G equals the seed
coordinate plus the leading height at the empirical maximum, up to o_P(1).
The stub bijection is required only eventually, allowing n=0 in the index. -/
theorem original_window_minimum_limit (c C q₀ β : ℝ) (cp : 0<c)
    (qp : 0<q₀) (βp : 0<β) (βq : β<q₀) (β1 : β<1)
    (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ) (a : ∀ n,Fin (n+1))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (indices : ∀ᶠ n in atTop,Nonempty (Fin (endCount (k n)) ≃ (Σ i,Fin (j n i))))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q₀≤(ν n).real {2}) :
    let g n := thresholdCDF (ν n)
    let F n := response (j n) (d n) (g n)
    let B n := b (j n) (d n) (g n)
    let A n := K (j n) (d n) (g n)
    let α n := GTAll.barrier (F n) (z n)
    let t n := B n/A n
    let w (n : ℕ) := sqrt (n*t n)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto (fun n : ℕ => n*(B n)^3/A n) atTop atTop →
    ∀ (X : ℝ),(∀ᶠ n : ℕ in atTop,|(((a n).val:ℝ)-n*α n)/w n|≤X) →
    let x (n : ℕ) := (((a n).val:ℝ)-n*α n)/w n
    ∀ e>0,Tendsto (fun n => (inputLaw (j n) (fun _ => ν n) (a n)
      (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)).real
      {s | e≤|sInf ((fun u => ((endCount (k n):ℝ)*exp (-2*u)-observedInactive (j n) s u)/(d n*w n)) ''
          Icc 0 (clockTime (16*t n)))-(x n+originalOrdinaryHeight (j n) (ν n) (t n) (d n) (z n/t n) s)|}) atTop (𝓝 0) := by
  intro g F B A α t w mx bp strong X coord x e ep
  obtain ⟨k₀,D,E,kp,Dp,Ep,all⟩ := true_prescribed_maximizer c C q₀ β qp βp βq β1
  have data : ∀ᶠ n : ℕ in atTop,
      0<B n ∧ k₀*(d n)^2≤A n ∧ B n≤D/d n ∧
      |z n/t n-1|≤E*(B n/d n) ∧ |α n/(B n^2/(2*A n))-1|≤E*(B n/d n) := by
    filter_upwards [dg.eventually all,degrees,atoms,mx,bp,eventually_gt_atTop (0:ℕ)] with n h jh a m pos nz
    obtain ⟨lo,_,hi,_,rate⟩ := h n nz (j n) jh.1 jh.2.1 jh.2.2 (ν n) a.1 a.2.1 a.2.2
    obtain ⟨r₁,r₂⟩ := rate (z n) m.1 m.2 pos
    exact ⟨pos,lo,(le_abs_self _).trans hi,r₁,r₂⟩
  have dp := dg.eventually_gt_atTop 0
  have Apos := (data.and dp).mono (fun n h => (mul_pos kp (sq_pos_of_pos h.2)).trans_le h.1.2.1)
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have cap := inv.const_mul D
  rw [mul_zero] at cap
  have smallB : Tendsto B atTop (𝓝 0) := squeeze_zero' (bp.mono fun _ h => h.le)
    (data.mono fun n h => h.2.2.1.trans_eq (by dsimp only [Function.comp_apply]; ring)) cap
  have Aone : ∀ᶠ n in atTop,1≤A n := by
    filter_upwards [data,dg.eventually_ge_atTop (max 1 k₀⁻¹)] with n h large
    have d1 := (le_max_left _ _).trans large
    have di := (le_max_right _ _).trans large
    have m := (mul_le_mul_of_nonneg_left di kp.le)
    rw [mul_inv_cancel₀ kp.ne'] at m
    exact m.trans ((mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (d n-1),d1] : d n≤d n^2) kp.le).trans h.2.1)
  have smallT : Tendsto t atTop (𝓝 0) := squeeze_zero'
    ((bp.and Apos).mono fun _ h => div_nonneg h.1.le h.2.le)
    ((bp.and Aone).mono fun _ h => div_le_self h.1.le h.2) smallB
  let C' := max C 0
  have cc : 0≤C' := le_max_right _ _
  have width : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C'*sqrt (d n) :=
    degrees.mono (fun n h i => (h.2.2 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)))
  have caps : ∀ᶠ n in atTop,∀ i,(j n i:ℝ)≤2*d n := by
    filter_upwards [width,dp,dg.eventually_ge_atTop (C'^2)] with n h pos big
    have bound := sqrt_le_sqrt big
    rw [sqrt_sq cc] at bound
    have r := mul_le_mul_of_nonneg_right bound (sqrt_nonneg (d n))
    rw [mul_self_sqrt pos.le] at r
    intro i; linarith only [(abs_le.mp (h i)).2,r]
  have tp := (bp.and Apos).mono fun n h => div_pos h.1 h.2
  have early : ∀ᶠ n in atTop,16*t n≤1/2 := (smallT.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))).mono fun _ h => by linarith
  let Λ (n : ℕ) := n*(B n)^3/A n
  let δ n := Λ n^(-(1/8:ℝ))
  let M n := Λ n^(1/4:ℝ)/32
  have ⟨shrinks,wide,price⟩ := shrinking_gaussian_penalty strong
  have big : Tendsto M atTop atTop := wide
  have localRate : Tendsto δ atTop (𝓝 0) := shrinks
  have globalCost := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp big).pow 2
  have cost := (globalCost.const_mul 32768).add ((localRate.const_mul 2048).div_const ((e/3)^2))
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_div,add_zero] at cost
  have latent := prescribed_original_latent_approximation c C q₀ β qp βp βq β1 j d z a ν dg degrees atoms mx bp strong X coord (e/6) (by positivity)
  have bound := cost.add latent
  rw [add_zero] at bound
  have rank := (gaussian_rank_scale_limits kp Dp Ep dg (data.mono fun n h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)).1
  have shift := smallT.const_mul (48*X)
  rw [mul_zero] at shift
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ bound
  filter_upwards [dg.eventually (original_positive_deficit_penalty c C q₀ β qp βp βq β1),degrees,atoms,mx,coord,
    price,big.eventually_gt_atTop 0,rank.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<16)),
    shift.eventually (gt_mem_nhds (by positivity : (0:ℝ)<e/6)),indices,dp,tp,bp,early,caps,eventually_gt_atTop (0:ℕ)] with
    n p deg atom maxim co priced mp high er idx dp' tp' bp' half cap np
  obtain ⟨idx⟩ := idx
  have test := p n np (j n) deg.1 deg.2.1 deg.2.2 (ν n) atom.1 atom.2.1 atom.2.2 (z n) maxim.1 maxim.2 bp'
  have thin : (ν n).real {1}*d n≤1 := by rw [atom.2.1,div_mul_cancel₀ _ dp'.ne']; exact sub_le_self _ (div_nonneg cp.le dp'.le)
  have mid : z n/t n∈Icc 0 16 := ⟨div_nonneg maxim.1.1 tp'.le,high.le⟩
  have ha : (a n).val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt
  have finite := physical_minimum_prices (j n) idx (ν n) (a n).val ha np dp' deg.2.1 tp' half cap thin
    mid (show 0≤sqrt (Λ n)/16 by positivity) priced.1 mp ep priced.2.le (α:=α n) (x:=x n) test.1
    (fun s hs => by
      rw [show sqrt (Λ n)/16*(s-z n/t n)^2=sqrt (Λ n)*(s-z n/t n)^2/16 by ring]
      exact (test.2 ((a n).val:ℝ) X co s hs).1)
    (fun s hs => (test.2 ((a n).val:ℝ) X co s hs).2.trans er.le)
  apply finite.trans_eq
  dsimp only [Function.comp_apply]
  rw [inv_pow,←div_eq_mul_inv]

end GTAll.Prescribed
