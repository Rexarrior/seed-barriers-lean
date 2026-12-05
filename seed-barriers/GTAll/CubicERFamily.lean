import GTAll.CubicERUpper
import GTAll.CubicScales
import GTAll.CubicERLate
import GTAll.TypedCoefficients

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ERFixedMargin GTAll.ERCenter GTAll.Rows GTAll.Marks GTAll.HitTimes GTAll.Endpoints Finset MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

noncomputable def erResponse (ν : Measure ℕ) (d : ℝ) (z : ℝ) := GTAll.ERCenter.response (thresholdCDF ν) (d*z)
noncomputable def cubicB (F : ℝ → ℝ) (d : ℝ) := d*(1-deriv F 0)
noncomputable def cubicK (F : ℝ → ℝ) (d : ℝ) := iteratedDeriv 2 F 0/d
noncomputable def cubicL (F : ℝ → ℝ) (d : ℝ) := iteratedDeriv 3 F 0/d^3
noncomputable def cubicHeight (F : ℝ → ℝ) (d : ℝ) := A (cubicB F d) (cubicK F d) (cubicL F d)/d^3

/-- Entire ER side for arbitrary moving threshold laws, before averaging
    over seed labels. Both constants precede the choice of all laws. -/
theorem er_cubic_family {B₀ B₁ K₀ L₀ L₁ q β γ : ℝ} (b0 : 0<B₀) (l0 : 0<L₀)
    (bands : (box B₀ B₁ K₀ L₀ L₁).Nonempty) (qp : 0<q) (bp : 0<β) (bq : β<q) (gp : 0<γ) (g1 : γ≤1) :
    ∃ T C : ℝ,0<T ∧ 0<C ∧ ∀ (d : ℕ → ℝ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)],
    Tendsto d atTop atTop → Tendsto (fun n : ℕ => d n^5/(n:ℝ)) atTop (𝓝 0) →
    (∀ᶠ n : ℕ in atTop,(ν n).real {0}=0 ∧ q≤(ν n).real {3} ∧
      (cubicB (erResponse (ν n) (d n)) (d n),cubicK (erResponse (ν n) (d n)) (d n),cubicL (erResponse (ν n) (d n)) (d n))∈box B₀ B₁ K₀ L₀ L₁) →
    ∀ᶠ n : ℕ in atTop,∀ (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=d n/n → ∀ S : Finset (Fin n),
      let H := cubicHeight (erResponse (ν n) (d n)) (d n)
      let t := ⌊β*n⌋₊
      let P := (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) μ)
      let Z := fun w : ((Fin n) → ℕ) × Innovations n (Fin n) => ((closure (graph w.2.1) w.1 S).card:ℝ)
      ((S.card:ℝ)≤(1-γ)*(n*H) → P.real {w | T*n/d n^2<Z w}≤C*d n^4/n) ∧
      ((1+γ)*(n*H)≤S.card → P.real {w | (n:ℝ)-Z w>n*endpointMiss t (ν n) μ+(n:ℝ)^(2/3:ℝ) ∨
        Z w<n*((ν n).real {3}*(binomLaw (Fin t) μ).real (Set.Ici 3))-(n:ℝ)^(2/3:ℝ)}≤C*d n^4/n+2*Real.exp (-2*(n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨T,ε,t1,ep,e1,bt,kt,ce,hend⟩ := band_scale (B₀:=B₀) (B₁:=B₁) (K₀:=K₀) (L₁:=L₁) l0 (by norm_num : (0:ℝ)≤16)
  have tp : 0<T := by linarith
  obtain ⟨c,M,cp,_,centers⟩ := uniform_centers B₀ B₁ K₀ L₀ L₁ T 16 b0 l0 tp bands hend
  obtain ⟨f,fp,tail⟩ := er_late qp bq ep
  let r := γ*c/16
  let m := L₀/12
  let ρ := m/4
  let U := 16*(T+T^2/2)/r^2
  let C := U+32/ρ^2*((32/31)/T^5+(16/15)/T^4)+32/f^2
  have rp : 0<r := by dsimp [r]; positivity
  have mp : 0<m := by dsimp [m]; positivity
  have pp : 0<ρ := by dsimp [ρ]; positivity
  have Up : 0<U := by dsimp [U]; positivity
  have ub : U≤C := by dsimp [C]; linarith only [show 0≤32/ρ^2*((32/31)/T^5+(16/15)/T^4) by positivity,show 0≤32/f^2 by positivity]
  refine ⟨T,C,tp,Up.trans_le ub,?_⟩
  intro d ν _ growth sparse data
  let F := fun n => erResponse (ν n) (d n)
  let B := fun n => cubicB (F n) (d n)
  let K := fun n => cubicK (F n) (d n)
  let L := fun n => cubicL (F n) (d n)
  have cert := centers d B K L F growth (by
    filter_upwards [data,growth.eventually (eventually_gt_atTop (0:ℝ))] with n law dp
    have a := GTAll.TypedMargin.atom_data (ν n) law.1
    exact ⟨law.2.2,poisson_fold_data tp dp _ a.2.2.2.1 a.1 a.2.2.2.2.1⟩)
  have pop : ∀ᶠ n : ℕ in atTop,d n^5≤(n:ℝ) := paper_regime growth sparse (Eventually.of_forall (fun _ _ h => h))
  filter_upwards [data,cert,pop,growth.eventually tail,growth.eventually (eventual_rank_scales (M:=M) gp cp tp mp ep)] with n data found n5 last rank
  obtain ⟨z,center⟩ := found
  have dp : 0<d n := by linarith only [rank.1]
  have nn := (pow_pos dp 5).trans_le n5
  haveI : Nonempty (Fin n) := ⟨⟨0,by exact_mod_cast nn⟩⟩
  have atoms := GTAll.TypedMargin.atom_data (ν n) data.1
  let g := thresholdCDF (ν n)
  have mass (i : ℕ) (hi : 3 ≤ i) : q≤g i := data.2.1.trans (measureReal_mono (by intro j hj; simpa only [Set.mem_singleton_iff.mp hj] using hi))
  have localData := poisson_fold_data tp dp g atoms.2.2.2.1 atoms.1 atoms.2.2.2.2.1
  have full := poisson_fold_data (sq_pos_of_pos dp) dp g atoms.2.2.2.1 atoms.1 atoms.2.2.2.2.1
  have b : B₀≤B n ∧ B n≤B₁ := data.2.2.1
  have u : -K₀≤K n ∧ K n≤K₀ := data.2.2.2.1
  have v : L₀≤L n := data.2.2.2.2.1
  have one := er_one_mass dp (ν n) data.1 (b0.le.trans b.1)
  have sc := rank.2.2 n n5
  intro μ _ rate S
  constructor
  · intro low
    have lo := er_lower_cubic S (ν n) μ dp tp cp gp g1 rate one.1 one.2 localData.monotone center rank.2.1 sc.1.le low
    exact lo.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ub (pow_nonneg dp.le _)) nn.le)
  · intro high
    refine er_upper_cubic (ε:=ε) S (ν n) μ rank.1 tp cp gp g1 bp.le fp mp rate one.1 one.2 center rank.2.1 (by linarith only [sc.1]) sc.2.1 ?_ ?_ high
    · intro y hy
      exact middle_drift full l0 tp (by norm_num) e1 rank.1 b.2 (abs_le.mpr u) v bt kt ce hy.1 hy.2
    · intro k hk
      have small := (div_le_div_iff₀ dp nn).mp hk.1
      have six : (6:ℝ)≤k := by
        have h : 6*d n≤ε*n := by
          apply (le_div_iff₀ dp).mp
          convert sc.2.2 using 1; ring
        exact (le_of_mul_le_mul_right (h.trans (by linarith only [small,mul_comm (k:ℝ) (d n)])) dp)
      exact last k g nn (rate ▸ (measureReal_mono (μ:=μ) (Set.subset_univ _)).trans_eq measureReal_univ_eq_one) (by exact_mod_cast six)
        (fun i => (atoms.2.2.2.1 i).1) mass hk
end GTAll.CubicPassage
