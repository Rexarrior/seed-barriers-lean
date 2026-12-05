import GTAll.ReferenceProjectedInputs
import GTAll.ReferenceFilteredCenter

namespace GTAll.Quenched
open Filter Topology MeasureTheory Set

def ReferenceCoefficients.centerAt (v : ReferenceCoefficients) (N d B : ℝ) (y : ℝ × ℝ) : Prop :=
  RetainedCenter ((N-v.firstCount)/N) (v.secondCount*(d/N)^2)
    (1+(d/N)*v.susceptibility) (v.susceptibility/N) ((d/N)^2*v.third) (B*N/d^4) y.1 y.2

noncomputable def selectedCenter (v : ReferenceCoefficients) (N d B : ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃ y,v.centerAt N d B y then Classical.choose h else (0,0)

private theorem selected_eq (v : ReferenceCoefficients) {N d B k F : ℝ} (has : v.centerAt N d B (k,F))
    (unique : ∀ j G,v.centerAt N d B (j,G) → j=k ∧ G=F) :
    selectedCenter v N d B=(k,F) := by
  classical
  have yes : ∃ y,v.centerAt N d B y := ⟨(k,F),has⟩
  rw [selectedCenter,dif_pos yes]
  obtain ⟨x,y⟩ := unique (Classical.choose yes).1 (Classical.choose yes).2 (Classical.choose_spec yes)
  exact Prod.ext x y

/-- The three equivalents of eq:qc-center-scales and the stationary slope
in probability, for the actual projected center of each original graph/label sample.
All rectangle, coefficient, zero and stationarity bounds are derived here. -/
theorem original_reference_center_scales {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let M i := (v i).secondCount*(D i/N i)^2
    let R i := retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*k i) ((D i/N i)^2*(v i).third) (F i)
    let t₀ i := c*N i/(q i*(D i)^3)
    let h₀ i := c^2*N i/(q i*(D i)^4)
    Tendsto (fun i => R i/t₀ i) l (𝓝 1) ∧ Tendsto (fun i => F i/h₀ i) l (𝓝 1) ∧
    Tendsto (fun i => k i/(h₀ i/2)) l (𝓝 1) ∧ Tendsto (fun i => M i*R i/(c/D i)) l (𝓝 1) := by
  intro P l N D q v k F M R t₀ h₀
  have idx := environment_index_tendsto P
  have dg := (component_window_rates pos lower upper).1
  have band := actual_coefficients_in_band cp qp pos lower upper ν μ label edge two
  obtain ⟨sus,_,m₂,_⟩ := original_environment_limits cp qp pos lower upper ν μ label edge two
  have sc : Tendsto (fun i => (v i).susceptibility/N i) l (𝓝 (1/c)) := by
    apply sus.congr'
    filter_upwards [band] with i h
    simp [v,h.2,empiricalCoefficients,N,D,q]
  have mc : Tendsto (fun i => (v i).secondCount/(N i*q i)) l (𝓝 1) := by
    apply m₂.congr'
    filter_upwards [band] with i h
    simp [v,h.2,empiricalCoefficients,N,D,q]
  apply filtered_empirical_center (fun i : EnvironmentPoint => i.1) idx cp Bp D q
    (fun i => (v i).firstCount) (fun i => (v i).secondCount) (fun i => (v i).susceptibility)
    (fun i => (v i).third) k F (dg.comp idx) sc mc
  obtain ⟨a,ap,z,zp,b,bp,C,Cp,all⟩ := uniform_retained_centers cp qp Bp largeB pos lower upper
  filter_upwards [band,idx.eventually all,idx.eventually two,idx.eventually (dg.eventually_ge_atTop 2),
    idx.eventually_gt_atTop 0] with i hh hgeom qbound d2 nz
  have np : 0<N i := by dsimp only [N]; exact_mod_cast nz
  have dp : 0<D i := zero_lt_two.trans_le d2
  have q1 : q i≤1 := measureReal_le_one
  have same : v i=empiricalCoefficients i := hh.2
  have hband : inCoefficientBand c (N i) (D i) (q i) (v i) := by simpa only [same] using hh.1
  obtain ⟨count,tw,ss,tt⟩ := hband
  have csl : 0≤1-(v i).firstCount*(D i/N i) := by
    have pay := (abs_le.mp count).1
    apply le_of_not_gt
    intro bad
    exact (not_le_of_gt (mul_neg_of_pos_of_neg dp bad)) (by linarith only [pay,cp])
  have mn : 0≤(v i).firstCount := by rw [same]; exact Nat.cast_nonneg _
  obtain ⟨k',F',cen,uniq,_,ku,_,_,stat,slo,_,tn,tu,_⟩ :=
    hgeom (q i) (v i).firstCount (v i).secondCount (v i).susceptibility (v i).third
      qbound q1 mn csl tw ss tt
  have choose : selectedCenter (v i) (N i) (D i) B=(k',F') := selected_eq (v i) cen uniq
  have kk : k i=k' := congrArg Prod.fst choose
  have ff : F i=F' := congrArg Prod.snd choose
  rw [kk,ff]
  obtain ⟨_,half,gn,gu,_⟩ := retained_rectangle_inputs np d2 cp (qp.trans_le qbound) Bp csl tw ss tt
  have spos : 0<(1/(2*c)/2)*D i := by positivity
  exact ⟨qp.trans_le qbound,q1,mn,by linarith only [csl],lt_of_lt_of_le (by norm_num) half,
    gn,gu,cen.1,ku,tn,tu,spos.trans_le slo,cen.2.2.1,stat⟩

end GTAll.Quenched
