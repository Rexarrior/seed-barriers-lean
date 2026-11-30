import GTAll.PrescribedPhysicalGaussianBridge
import GTAll.PrescribedGaussianBridgeScales
import GTAll.PrescribedGaussianCoordinateBudget
import GTAll.PrescribedGaussianSparsity
import GTAll.PrescribedWindowEarlySurvivalLimit

namespace GTAll.Prescribed
open MeasureTheory Finset Filter Topology Set Real GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins
local instance fullBridgeSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance fullBridgeSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

private theorem bridge_scale_majorant (s v x y τ l : ℝ)
    (hs : 0≤s) (hv : v≤1) (hx : 0≤x) (hy : 0≤y) (ht : 0≤τ) (hl : 0≤l) :
    (1+v+x+s*y)/l+τ≤(2+s)*((1+x+y)/l+τ) := by
  have a : 1+v+x+s*y ≤ (2+s)*(1+x+y) := by
    nlinarith only [hs,hv,hx,hy,mul_nonneg hs hx]
  have b := div_le_div_of_nonneg_right a hl
  rw [mul_div_assoc] at b
  nlinarith only [b,ht,mul_nonneg hs ht]

/-- Equation (pw-gaussbridge) at the actual sixth-root horizon and for
the original stopped exploration. Constants and the large-n cutoff are
chosen before the cardinality is tested in the Gaussian coordinate band. -/
theorem original_gaussian_full_bridge (c C q β : ℝ) (cp : 0<c) (qp : 0<q) (βp : 0<β)
    (βq : β<q) (β1 : β<1) (j : ∀ n,Fin n → ℕ) (d z : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let g n := thresholdCDF (ν n)
    let F n := response (j n) (d n) (g n)
    let B n := b (j n) (d n) (g n)
    let A n := K (j n) (d n) (g n)
    let α n := GTAll.barrier (F n) (z n)
    let t n := B n/A n
    let Λ (n : ℕ) := n*(B n)^3/A n
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let u n := clockTime (16*t n)
    let r n := max ((A n*J n/n)^((6:ℝ)⁻¹)/A n) (u n)
    let price n := (1+((d n)^2/A n)*B n+((Finset.univ.image (j n)).card:ℝ)*B n)/Λ n+
      (B n)^2/((d n)^2*(Λ n)^2)
    (∀ᶠ n in atTop,z n∈Icc 0 β ∧ ∀ y∈Icc 0 β,GTAll.barrier (F n) y≤α n) →
    (∀ᶠ n in atTop,0<B n) → Tendsto Λ atTop atTop →
    ∀ X : ℝ,∃ L>0,∃ M>0,∀ᶠ n : ℕ in atTop,∀ a : ℕ,∀ ha : a≤Fintype.card (Fin n),
      |((a:ℝ)-n*α n)/sqrt (n*t n)|≤X →
      let E := passedPhysicalHorizon (idx n) (u n) \ passedPhysicalHorizon (idx n) (r n)
      (inputLaw (j n) (fun _ => ν n) a ha).real E≤L*price n ∧ L*price n≤M/Λ n := by
  intro g F B A α t Λ J u r price mx bp strong X
  obtain ⟨lo,D,T,lp,Dp,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  obtain ⟨ε,ep,Z,Zp,bridge⟩ := physical_gaussian_bridge c C q β cp qp βp βq β1
  let S := 1+|X|
  let L := Z*(2+S)
  let M := L*(2+D/lo+(2*|C|+1)*D+D^2)
  have Sn : 0≤S := by dsimp only [S]; positivity
  have Lp : 0<L := by dsimp only [L]; positivity
  have mp : 0<M := by dsimp only [M]; positivity
  have data : ∀ᶠ n in atTop,(lo*(d n)^2≤A n ∧ A n≤4*(d n)^2) ∧
      B n≤D/d n ∧ |α n/((B n)^2/(2*A n))-1|≤T*(B n/d n) := by
    filter_upwards [dg.eventually model,degrees,atoms,mx,bp,eventually_gt_atTop (0:ℕ)] with n all deg atms max bn nz
    obtain ⟨low,high,bound,_,rate⟩ := all n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) atms.1 atms.2.1 atms.2.2
    exact ⟨⟨low,high⟩,(le_abs_self _).trans bound,((rate (z n) max.1 max.2 bn).2)⟩
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp dg
  have limD := inv.const_mul D
  rw [mul_zero] at limD
  have bz : Tendsto B atTop (𝓝 0) := squeeze_zero' (bp.mono fun _ b => b.le)
    (data.mono fun n v => v.2.1.trans_eq (by dsimp only [Function.comp_apply]; ring)) limD
  have err := (bz.mul inv).const_mul T
  simp only [mul_zero] at err
  have sparse := (original_gaussian_degree_sparsity c C q β qp βp βq β1 j d ν dg degrees atoms bp strong).2
  have horizon := (gaussian_comparison_horizon lp (by norm_num : (0:ℝ)<4) dg sparse (data.mono fun _ v => v.1) bp bz).2 ε ep
  refine ⟨L,Lp,M,mp,?_⟩
  filter_upwards [dg.eventually bridge,data,horizon,err.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),bp,
    dg.eventually_ge_atTop 1,degrees,atoms,strong.eventually_ge_atTop ((4*(|X|+1))^2),strong.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with n pr dat horiz tiny bpos d1 deg atms big one nz
  intro a ha coord E
  have dp := zero_lt_one.trans_le d1
  have kp := (mul_pos lp (sq_pos_of_pos dp)).trans_le dat.1.1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have radius : |α n/((B n)^2/(2*A n))-1|≤1/2 :=
    dat.2.2.trans (le_of_lt (by simpa only [Function.comp_apply,div_eq_mul_inv] using tiny))
  have mid : 0<(B n)^2/(2*A n) := by positivity
  have lb : (1/2:ℝ)≤α n/((B n)^2/(2*A n)) := by linarith only [(abs_le.mp radius).1]
  have ub : α n/((B n)^2/(2*A n))≤2 := by linarith only [(abs_le.mp radius).2]
  have low : (B n)^2/(4*A n)≤α n := (show (B n)^2/(4*A n)=(1/2)*((B n)^2/(2*A n)) by ring).trans_le ((le_div_iff₀ mid).mp lb)
  have high : α n≤(B n)^2/A n := ((div_le_iff₀ mid).mp ub).trans_eq (by ring)
  have budget := gaussian_coordinate_budget np kp bpos big low high coord
  have ap : 0<a := by exact_mod_cast budget.1
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,deg.1 i⟩⟩⟩
  have raw := pr n (k n) nz (j n) (idx n) deg.1 deg.2.1 deg.2.2 (ν n) atms.1 atms.2.1 atms.2.2
    a ha ap S (r n) bpos budget.2 horiz.1 horiz.2.1 horiz.2.2
  have eq : E={s | stopped (idx n) s∈Ioc (u n) (r n)} := by
    ext s
    simp only [E,passedPhysicalHorizon,Set.mem_diff,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount (k n)))),not_lt,Set.mem_Ioc]
  rw [eq]
  have Λp := zero_lt_one.trans_le one
  have kv : 0≤((d n)^2/A n)*B n := by positivity
  have cb : 0≤((Finset.univ.image (j n)).card:ℝ)*B n := by positivity
  have tail : 0≤(B n)^2/((d n)^2*(Λ n)^2) := by positivity
  have oneInv := inv_le_one_of_one_le₀ d1
  constructor
  · apply raw.trans
    change Z*(_/Λ n+_)≤L*price n
    dsimp only [L,price]
    rw [show ∀ t : ℝ,Z*(2+S)*t=Z*((2+S)*t) from fun t => mul_assoc _ _ _]
    apply mul_le_mul_of_nonneg_left _ Zp.le
    simpa only [mul_assoc] using bridge_scale_majorant S (d n)⁻¹ (((d n)^2/A n)*B n)
      (((Finset.univ.image (j n)).card:ℝ)*B n) ((B n)^2/((d n)^2*(Λ n)^2)) (Λ n) Sn oneInv kv cb tail Λp.le
  · have rate := gaussian_bridge_rate_on_degree_list (j n) d1 lp Dp.le bpos.le dat.2.1 dat.1.1 one (by norm_num : (0:ℝ)≤1) deg.2.2
    simp only [one_mul] at rate
    have inc : 1≤1+(d n)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr dp.le)
    have weak := add_le_add_right (add_le_add_right inc (((d n)^2/A n)*B n)) (((Finset.univ.image (j n)).card:ℝ)*B n)
    have total := add_le_add_right (div_le_div_of_nonneg_right weak Λp.le) ((B n)^2/((d n)^2*(Λ n)^2))
    exact (mul_le_mul_of_nonneg_left (total.trans rate) Lp.le).trans_eq (by dsimp only [M]; ring)
end GTAll.Prescribed
