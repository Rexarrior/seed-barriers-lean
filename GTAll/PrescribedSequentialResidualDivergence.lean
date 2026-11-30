import GTAll.PrescribedGaussianResidualGraphList
import GTAll.PrescribedSequentialBrownianNormalWindow
import GTAll.PrescribedGaussianDegreeList
import GTAll.PrescribedWindowExactUnits
import GTAll.PrescribedBrownianUnits
namespace GTAll.Prescribed
open MeasureTheory Filter Topology Real Set ProbabilityTheory GTAll.GaussianLimit GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.GraphPorts

/-- The diverging positive slope case of the sequential corollary, uniformly
in all legal integer budgets on the original uniform prescribed graph. -/
theorem residual_sequential_window_at_diverging_slope (c C q β κ : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (βhalf : β<1/2) (κp : 0<κ)
    (j : ∀ n,Fin n → ℕ) (graph : ∀ n,listGraphical (j n)) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧ ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (target : ℕ → ℕ) (tol : ℕ → ℝ)
    (paid : Tendsto (fun n : ℕ => (n:ℝ)*(tol n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<tol n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*tol n⌉₊)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0))
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (joints : ∀ (m : ℕ) (v : Fin m → NNReal),
      P.map (fun ω (i : Fin m) => B (∑ k : Fin m, (if k ≤ i then (v k:ℝ) else 0)) ω)=
      (Measure.pi (fun k => gaussianReal 0 (v k))).map
        (fun z (i : Fin m) => ∑ k : Fin m, (if k ≤ i then z k else 0)))
    :
    let F n := response (j n) (d n) (thresholdCDF (ν n))
    let D n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let slopeAt n := D n*U n
    let α n := sSup (GTAll.barrier (F n) '' Icc 0 β)
    Tendsto slopeAt atTop atTop → ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),
      |listIgnitionProbability (j n) (graph n) (ν n) (target n) a -
        parabolicSurvival P B (((a.val:ℝ)-n*α n)/U n+(max (slopeAt n) 0)^2/2) (slopeAt n)|<ε := by
  intro F D A U slopeAt α slope
  let w (n : ℕ) := sqrt (n*(D n/A n))
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq (βhalf.trans (by norm_num))
  have units : ∀ᶠ n : ℕ in atTop,0<D n ∧ 0<U n ∧ 0<w n ∧ 0<slopeAt n ∧
      n*(D n)^3/A n=(slopeAt n)^3 ∧ w n/U n=sqrt (slopeAt n) := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ),dg.eventually_gt_atTop 0,
      slope.eventually_gt_atTop 0] with n given deg atom nz dp sign
    have val := given n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) atom.1 atom.2.1 atom.2.2
    have kp := (mul_pos lp (sq_pos_of_pos dp)).trans_le val.1
    have np : 0<(n:ℝ) := by exact_mod_cast nz
    have up := (brownian_units np kp).1
    have bp : 0<D n := pos_of_mul_pos_left sign up.le
    exact ⟨bp,up,sqrt_pos.mpr (mul_pos np (div_pos bp kp)),sign,exact_window_units np kp bp⟩
  have strong : Tendsto (fun n : ℕ => n*(D n)^3/A n) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 3≠0)).comp slope).congr' (units.mono fun _ h => h.2.2.2.2.1.symm)
  have graphLimit := gaussian_residual_window_for_graphical_lists c C q β κ cp qp βp βq βhalf κp target tol
    j graph d ν dg degrees atoms paid room (units.mono fun _ h => h.1) strong
  have profile := brownian_sequential_uniform_normal_window P B bm ct law gauss future joints slopeAt slope
  intro ε ep
  filter_upwards [units,graphLimit (ε/2) (half_pos ep),profile (ε/2) (half_pos ep)] with n u first second
  intro a
  let t := ((a.val:ℝ)-n*α n)/w n
  have same : (slopeAt n)^2/2+t*sqrt (slopeAt n)=((a.val:ℝ)-n*α n)/U n+(max (slopeAt n) 0)^2/2 := by
    rw [max_eq_left u.2.2.2.1.le,←u.2.2.2.2.2]
    dsimp only [t]; field_simp [u.2.1.ne',u.2.2.1.ne']; ring
  have price := second t
  rw [same,abs_sub_comm] at price
  exact (abs_sub_le _ (standardCDF t) _).trans_lt ((add_lt_add (first a) price).trans_eq (add_halves ε))
end GTAll.Prescribed
