import GTAll.CubicPrescribedEndpoints
import GTAll.CubicPrescribedSigns
import GTAll.FixedMarginPrescribed

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ClockMargins GTAll.ERFixedMargin GTAll.Clocks GTAll.Prescribed GTAll.ERCenter GTAll.TypedMargin GTAll.Endpoints GTAll.GraphPorts Finset MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

noncomputable def degreeResponse {n : ℕ} (deg : Fin n → ℕ) (ν : Measure ℕ) (d : ℝ) :=
  GTAll.Prescribed.response deg d (thresholdCDF ν)

theorem prescribed_cubic_family {B₀ B₁ K₀ L₀ L₁ q β γ C : ℝ} (b0 : 0<B₀) (l0 : 0<L₀)
    (bands : (box B₀ B₁ K₀ L₀ L₁).Nonempty) (qp : 0<q) (bp : 0<β) (b1 : β<1) (bq : β<q) (gp : 0<γ) (g1 : γ≤1) :
    ∃ J A c : ℝ,0<J ∧ 0<A ∧ 0<c ∧ ∀ (d : ℕ → ℝ) (deg : (n : ℕ) → Fin n → ℕ) (ν : ℕ → Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)],Tendsto d atTop atTop → Tendsto (fun n : ℕ => d n^7/(n:ℝ)) atTop (𝓝 0) →
    (∀ᶠ n : ℕ in atTop,mean (fun i => (deg n i:ℝ))=d n ∧ (∀ i,|(deg n i:ℝ)-d n|≤C*Real.sqrt (d n)) ∧
      (ν n).real {0}=0 ∧ q≤(ν n).real {3} ∧
      let F := degreeResponse (deg n) (ν n) (d n)
      (cubicB F (d n),cubicK F (d n),cubicL F (d n))∈box B₀ B₁ K₀ L₀ L₁) →
    ∀ᶠ n : ℕ in atTop,∀ (k : ℕ) [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg n i)))
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))],
    CubicGraphConclusions (ν n) idx (d n) γ β (cubicHeight (degreeResponse (deg n) (ν n) (d n)) (d n)) J
       (A*(1+d n^2)*(1+Real.log (d n))*Real.exp (-c*(n/d n^4))) ∧
       cubicDelta (deg n) β≤4*(1+d n^2)*Real.exp (-(β/4*d n)) := by
  obtain ⟨T,ε,t1,ep,e1,bt,kt,ce,hend⟩ := band_scale (B₀:=B₀) (B₁:=B₁) (K₀:=K₀) (L₁:=L₁) l0 (by norm_num : (0:ℝ)≤256)
  have tp : 0<T := by linarith
  obtain ⟨c,M,cp,M1,centers⟩ := uniform_centers B₀ B₁ K₀ L₀ L₁ T 256 b0 l0 tp bands hend
  obtain ⟨f,fp,late⟩ := prescribed_late qp b1.le bq ep
  let m := L₀/12
  let h := min (γ*c/8) (min m f)
  let ρ := (1-β)*h/8
  let J := 2*M+1
  let Z := J+earlyCoefficient 4 T
  have mp : 0<m := by dsimp [m]; positivity
  have hp : 0<h := lt_min (by positivity) (lt_min mp fp)
  have rp : 0<ρ := by dsimp [ρ]; exact div_pos (mul_pos (sub_pos.mpr b1) hp) (by norm_num)
  have jp : 0<J := by dsimp [J]; linarith
  have za : 0<Z := by dsimp [Z,earlyCoefficient]; have s := sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0:ℝ)≤1)); positivity
  have units (v : ℝ) (hb : h≤v) : 8*ρ≤(1-β)*v := by
    convert mul_le_mul_of_nonneg_left hb (sub_pos.mpr b1).le using 1; dsimp [ρ]; ring
  obtain ⟨A,c',Ap,cpos,pass⟩ := cubic_physical_passage T ε β ρ J 4 t1 bp b1 rp jp (by norm_num)
  refine ⟨Z,A,c',za,Ap,cpos,?_⟩
  intro d deg ν _ growth sparse data
  let F := fun n => degreeResponse (deg n) (ν n) (d n)
  let B := fun n => cubicB (F n) (d n)
  let K := fun n => cubicK (F n) (d n)
  let L := fun n => cubicL (F n) (d n)
  have caps := growth.eventually (degree_band C)
  have mesh : ∀ᶠ n : ℕ in atTop,T≤d n^2 := by
    filter_upwards [growth.eventually (eventually_ge_atTop T),growth.eventually (eventually_ge_atTop (1:ℝ))] with n a b
    exact a.trans (by simpa using pow_le_pow_right₀ b (show 1≤2 by decide))
  have cert := centers d B K L F growth (by
    filter_upwards [data,caps,mesh,eventually_ge_atTop (1:ℕ)] with n hd band bound n1
    haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    have dp : 0<d n := by linarith only [band.1]
    have pos (i) : 0<deg n i := by exact_mod_cast (show (0:ℝ)<deg n i by linarith only [(band.2 _ (hd.2.1 i)).1,dp])
    have atms := atom_data (ν n) hd.2.2.1
    exact ⟨hd.2.2.2.2,prescribed_fold_data (deg n) tp dp bound hd.1 pos (fun i => (band.2 _ (hd.2.1 i)).2)
      _ atms.1 atms.2.2.2.1 atms.2.2.2.2.1⟩)
  filter_upwards [data,caps,cert,growth.eventually pass,growth.eventually late,
    growth.eventually (cubic_reference_sizes c M γ cp gp g1),growth.eventually (original_initial_mass C),
    growth.eventually (inverse_small T 1 (by decide) ε ep),growth.eventually (inverse_small ε 1 (by decide) β bp),
    growth.eventually (inverse_small M 1 (by decide) (γ*c/4) (by positivity)),growth.eventually (eventually_ge_atTop (8:ℝ)),
    sparse.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℕ)] with n hd env found passage late ref simple mesh edge small d8 rare n1
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have d1 : 1≤d n := by linarith
  have dp : 0<d n := by linarith
  have pop := (pow_le_pow_right₀ d1 (show 4≤7 by decide)).trans ((div_lt_one np).mp rare).le
  have lower (i) := (env.2 _ (hd.2.1 i)).1
  have upper (i) := (env.2 _ (hd.2.1 i)).2
  have pos (i) : 0<deg n i := by exact_mod_cast (show (0:ℝ)<deg n i by linarith only [lower i,dp])
  have atms := atom_data (ν n) hd.2.2.1
  have atom := prescribed_one_mass (deg n) (ν n) (by linarith) hd.1 lower (b0.le.trans hd.2.2.2.2.1.1)
  have full := prescribed_fold_data (deg n) (sq_pos_of_pos dp) dp le_rfl hd.1 pos upper _ atms.1 atms.2.2.2.1 atms.2.2.2.2.1
  have base : B n≤B₁ := hd.2.2.2.2.1.2
  have kcap : |K n|≤K₀ := abs_le.mpr hd.2.2.2.2.2.1
  have lmin : L₀≤L n := hd.2.2.2.2.2.2.1
  have medium (y : ℝ) (hy : y∈Set.Icc (T/d n^2) (ε/d n)) : m*d n^3*y^3≤F n y-y :=
    middle_drift full l0 tp (by norm_num) e1 d1 base kcap lmin bt kt ce hy.1 hy.2
  have three (j : ℕ) (hj : 3≤j) : q≤thresholdCDF (ν n) j := hd.2.2.2.1.trans (measureReal_mono (by intro i hi; simpa only [Set.mem_singleton_iff.mp hi] using hj))
  have far := late (deg n) (thresholdCDF (ν n)) hd.1 lower atms.1 atms.2.2.2.1 atms.2.2.2.2.1 three
  have band1 := (probability_properties dp hd.1 pos atms.1 atms.2.2.2.1 atms.2.2.2.2.1).2.2
  have xb : T/d n^2≤ε/d n := by
    rw [div_le_div_iff₀ (pow_pos dp 2) dp]
    have h := (div_lt_iff₀ dp).mp (by simpa only [pow_one] using mesh)
    nlinarith only [mul_le_mul_of_nonneg_right h.le dp.le]
  have bb : ε/d n≤β := by simpa only [pow_one] using edge.le
  obtain ⟨s,center⟩ := found
  let H := cubicHeight (F n) (d n)
  have loH : c/d n^3≤H := div_le_div_of_nonneg_right center.A_band.1 (pow_nonneg dp.le 3)
  have hiH : H≤M/d n^3 := div_le_div_of_nonneg_right center.A_band.2 (pow_nonneg dp.le 3)
  obtain ⟨pl,ph,ln,hn,_,_,ls,hs,low,high⟩ := ref n H pop loH hiH
  let lo := lowerReference (n*H) γ
  let hi := upperReference (n*H) γ
  have hl : lo≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using ln
  have hh : hi≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  have positive : ∀ᵐ j ∂ν n,0<j := by
    rw [ae_iff]; change ν n {j | ¬0<j}=0
    rw [show {j : ℕ | ¬0<j}={0} by ext j; simp]; exact ((ENNReal.toReal_eq_zero_iff _).mp hd.2.2.1).resolve_right (measure_ne_top _ _)
  intro k _ _ _ idx _ _ _ _
  have total := Fintype.card_congr idx
  simp only [Fintype.card_fin,Fintype.card_sigma] at total
  have size : (endCount k:ℝ)=n*d n := by
    have h := hd.1
    unfold mean at h; rw [Fintype.card_fin] at h
    rw [total,Nat.cast_sum,←h]; field_simp
  have minMass := simple _ n k (endCount_eq k) size ((pow_le_pow_right₀ d1 (show 2≤4 by decide)).trans pop) (deg n) idx hd.2.1
  rw [neg_mul] at minMass
  obtain ⟨time,hit,minus,plus,mid,last⟩ := prescribed_signs (deg n) (ν n) dp cp gp g1 b1 hd.1 size xb bb
    (by simpa only [pow_one] using small.le) center medium far band1 rp (units _ (min_le_left _ _))
    (units _ ((min_le_right _ _).trans (min_le_left _ _))) (units _ ((min_le_right _ _).trans (min_le_right _ _)))
  have badLo := (passage n k (deg n) (fun _ => ν n) idx lo hl pop size pos upper (fun _ => atom) (fun _ => positive) pl ls xb bb).1 _ time minus
  have badHi := (passage n k (deg n) (fun _ => ν n) idx hi hh pop size pos upper (fun _ => atom) (fun _ => positive) ph hs xb bb).2 plus mid last
  exact ⟨cubic_graph_transfer (deg n) (ν n) idx d1 time.1 jp.le (hit.le.trans center.peak.interior.2.le) minMass pos upper hd.2.2.1 atom lo hi hl hh pl ph ls low high badLo badHi,
    prescribed_delta_bound (deg n) bp b1 d8 lower upper⟩
end GTAll.CubicPassage
