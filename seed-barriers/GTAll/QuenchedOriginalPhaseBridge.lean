import GTAll.QuenchedObservedBridgeCosts
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Marks
open Classical
local instance (priority := 2000) originalPhaseBridgeFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1250000
attribute [local irreducible] observedBridgeCosts selectedCenter projectedCoefficients manuscriptDeadlineMask graphModel graphInitial graphWalk paperPassingBridge

private noncomputable def phaseComponents {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) : Fintype H.ConnectedComponent := inferInstance

/-- Both printed comparisons on the original one-copy law, integrated
over the observed threshold/edge environment, the exact private seeds,
the untouched edges, the clocks and the independent private fillers.
The scalar tail permits an unmasked reference on failing private seeds.
All constants precede the choice of the observed environment and budget. -/
theorem original_observed_phase_bridge {d : ℕ → ℝ} {qmin c B J K₀ A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Ap : 0<A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ G>0,∃ C>0,∃ c₇>0,∃ c₈>0,
    (∀ j : ℕ,Tendsto (fun n : ℕ => (n:ℝ)^j*(C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
      C*exp (-c₈*n/((d n)^4*(log n)^2)))) atTop (𝓝 0)) ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (ν : ℕ → Measure ℕ) [∀ l,IsProbabilityMeasure (ν l)] (μ : ℕ → Measure Bool) [∀ l,IsProbabilityMeasure (μ l)],
    (∀ᵐ v ∂ν n,0<v) → qmin≤(ν n).real {2} →
    ∀ (budget : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,budget r H≤n)
      (ord scan : Equiv.Perm (Fin n)) (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),
        H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (t v : ℝ),0<v →
    ∃ edge : d n/n<1,
    let q := (ν n).real {2}
    let P := referenceEnvironmentLaw ν μ n
    let f (z : ReferenceInput n) := observedBridgeCosts z budget kn ord scan walk c (d n) q A B J K₀ a₀ C₀ C_m t v edge
    let ℓ := log n
    let η := C*(n+1)*exp (-c₇*n/((d n)^5*ℓ^10))+C*exp (-c₈*n/((d n)^4*ℓ^2))
    let β := 1/ℓ^2+ℓ^2/(d n)^2
    (∫ z,(f z).1 ∂P)≤t^2*G*β+4*η ∧
      (∫ z,(f z).2.1 ∂P)≤G*β/v^2+η+(∫ z,(f z).2.2 ∂P) := by
  let D := 4*(A+1)/(c/2)^2
  have dp : 0<D := by dsimp only [D]; positivity
  obtain ⟨G,Gp,C,Cp,c₇,p₇,c₈,p₈,decay,bridge⟩ := uniform_original_passing_bridge
    (C₀:=C₀) qp cp Bp Jp Kp dp small smallc cm largeB chooseJ pos lower upper
  have centers := actual_passing_selected_center cp qp Bp largeB pos lower upper
  refine ⟨G,Gp,C,Cp,c₇,p₇,c₈,p₈,decay,?_⟩
  filter_upwards [bridge,centers,pos,eventually_gt_atTop (0:ℕ)] with n uniform exactCenter dn nz
  intro ν _ μ _ support qq budget kn ord scan walk t v vp
  refine ⟨uniform.2.1,?_⟩
  intro q P f ℓ η β
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have qrange : q∈Set.Icc qmin 1 := ⟨qq,measureReal_le_one⟩
  have labels : ∀ᵐ z ∂P,∀ i,0<z.1 i := by
    have rows : ∀ᵐ r ∂Measure.pi (fun _ : Fin n => ν n),∀ i,0<r i := ae_all_iff.mpr
      (fun i => (coordinate_law (fun _ : Fin n => ν n) i).quasiMeasurePreserving.ae support)
    exact (Measure.quasiMeasurePreserving_fst (μ:=Measure.pi (fun _ : Fin n => ν n))
      (ν:=Measure.pi (fun _ : Address n (Fin n) => μ n))).ae rows
  have bounds : ∀ᵐ z ∂P,(f z).1≤t^2*G*β+4*η ∧ (f z).2.1≤G*β/v^2+η+(f z).2.2 := by
    filter_upwards [labels] with z rv
    apply observed_bridge_from_passing z budget kn ord scan walk c (d n) q A B J K₀ a₀ C₀ C_m t v G C c₇ c₈
      uniform.2.1 dn np Gp.le Cp.le vp
    intro S pass
    let H := (graph z.2).induce {i | z.1 i=1}
    let θ := selectedCenter (projectedCoefficients c (d n) q ⟨n,z⟩) n (d n) B
    have genericPass := (observed_mask_presentation z.1 H inferInstance (phaseComponents z.1 H) inferInstance inferInstance S.val ord scan (walk z.1 H) c (d n) q B D a₀ C₀ C_m θ.1).mp pass
    have center := exactCenter q qrange D a₀ C₀ C_m _ z z.1 H rfl rfl (fun _ => rfl) rv S ord scan (walk z.1 H) genericPass
    exact uniform.2.2 q qrange _ z.1 rv H S ord scan (walk z.1 H) θ.1 θ.2 center genericPass uniform.2.1
  have non (z) := observed_bridge_costs_nonnegative z budget kn ord scan walk c (d n) q A B J K₀ a₀ C₀ C_m t v uniform.2.1
  have bounded {g : ReferenceInput n → ℝ} {k : ℝ} (hn : ∀ z,0≤g z) (hk : ∀ᵐ z ∂P,g z≤k) : Integrable g P :=
    (integrable_const k).mono' (measurable_of_countable _).aestronglyMeasurable
      (hk.mono (fun z h => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hn z)] using h))
  have i₁ := bounded (fun z => (non z).1) (bounds.mono (fun _ h => h.1))
  have i₂ := bounded (fun z => (non z).2.1) (bounds.mono (fun z h => h.2.trans (add_le_add_left (non z).2.2.2 _)))
  have i₃ := bounded (fun z => (non z).2.2.1) (.of_forall (fun z => (non z).2.2.2))
  have one := integral_mono_ae i₁ (integrable_const _) (bounds.mono (fun _ h => h.1))
  have two := integral_mono_ae i₂ ((integrable_const _).add i₃) (bounds.mono (fun _ h => h.2))
  change (∫ z,(f z).2.1 ∂P) ≤ ∫ z,(G*β/v^2+η)+(f z).2.2 ∂P at two
  have imask : Integrable (fun z => (f z).2.2) P := i₃
  rw [integral_add (integrable_const (G*β/v^2+η)) imask] at two
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using And.intro one two
end GTAll.Service
