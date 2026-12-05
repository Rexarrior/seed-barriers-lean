import GTAll.QuenchedUnrestrictedTailRange
import GTAll.QuenchedOriginalPhaseBridge
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Marks GTAll.Energy
open Classical
attribute [local instance 2000] originalPhaseBridgeFinEq
attribute [local instance] fourierExactMeas fourierExactDisc
attribute [local irreducible] paperUnrestrictedScalarBridge unrestrictedSeedTail selectedCenter projectedCoefficients manuscriptDeadlineMask graphModel graphInitial graphWalk
set_option maxHeartbeats 1750000

private noncomputable def fullTapeComponents {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) : Fintype H.ConnectedComponent := inferInstance

/-- Passing-seed scalar tails on the physical unrestricted terminal word,
integrated over every original threshold/edge observation and the private
seed law. A failed private seed is charged once. -/
theorem original_unrestricted_scalar_tail_averaged {d : ℕ → ℝ} {qmin c B J K₀ A a₀ C₀ C_m : ℝ}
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
      H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (v : ℝ),0<v →
    ∃ edge : d n/n<1,
    let q := (ν n).real {2}
    let P := referenceEnvironmentLaw ν μ n
    let H (e : ReferenceInput n) := (graph e.2).induce {i | e.1 i=1}
    let θ (e : ReferenceInput n) := selectedCenter (projectedCoefficients c (d n) q ⟨n,e⟩) n (d n) B
    let Δ := 4*(A+1)/(c/2)^2
    let σ (e : ReferenceInput n) := fixedSeedLaw (kn e.1 (H e))
    let mask (e : ReferenceInput n) (S : ExactSeeds n (budget e.1 (H e))) :=
      manuscriptDeadlineMask (graphModel e.1 (H e) S.val (fun _ => 0) (labelOrder scan) (graphWalk e.1 (H e) (walk e.1 (H e))) n (n+1) none)
        (graphInitial e.1 (H e) S.val (labelOrder ord)) c (d n) q B Δ a₀ C₀ C_m (θ e).1
    let tail (e : ReferenceInput n) (S : ExactSeeds n (budget e.1 (H e))) := unrestrictedSeedTail e.1 (H e) S
      ord scan (walk e.1 (H e)) (d n) q c B J K₀ Δ a₀ C₀ C_m (θ e).1 (θ e).2 v edge
    let ℓ := log n
    let η := C*(n+1)*exp (-c₇*n/((d n)^5*ℓ^10))+C*exp (-c₈*n/((d n)^4*ℓ^2))
    let β := 1/ℓ^2+ℓ^2/(d n)^2
    (∫ e,∫ S,tail e S ∂σ e ∂P)≤G*β/v^2+η+(∫ e,(σ e).real {S | ¬mask e S} ∂P) := by
  let Δ := 4*(A+1)/(c/2)^2
  have Dp : 0<Δ := by dsimp only [Δ]; positivity
  obtain ⟨G,Gp,C,Cp,c₇,p₇,c₈,p₈,decay,bridge⟩ := uniform_original_unrestricted_scalar_bridge (C₀:=C₀)
    qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ pos lower upper
  have centers := actual_passing_selected_center cp qp Bp largeB pos lower upper
  refine ⟨G,Gp,C,Cp,c₇,p₇,c₈,p₈,decay,?_⟩
  filter_upwards [bridge,centers,pos,eventually_gt_atTop (0:ℕ)] with n uniform center dp nz
  intro ν _ μ _ support qq budget kn ord scan walk v vp
  refine ⟨uniform.2.1,?_⟩
  intro q P H θ Δ' σ mask tail ℓ η β
  haveI (e : ReferenceInput n) : IsProbabilityMeasure (σ e) := by dsimp only [σ]; unfold fixedSeedLaw; infer_instance
  let price := G*β/v^2+η
  have pn : 0≤price := by dsimp only [price,β,η]; positivity
  have labels : ∀ᵐ e ∂P,∀ i,0<e.1 i := (Measure.quasiMeasurePreserving_fst
    (μ:=Measure.pi (fun _ : Fin n => ν n)) (ν:=Measure.pi (fun _ : Address n (Fin n) => μ n))).ae
      (ae_all_iff.mpr (fun i => (coordinate_law (fun _ : Fin n => ν n) i).quasiMeasurePreserving.ae support))
  have rng e S : tail e S∈Set.Icc (0:ℝ) 1 := by
    exact unrestricted_seed_tail_range ..
  have bounded e : (∫ S,tail e S ∂σ e)∈Set.Icc (0:ℝ) 1 := ⟨integral_nonneg (fun S => (rng e S).1),
    (integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun S => (rng e S).2)).trans_eq (by simp)⟩
  have price' : ∀ᵐ e ∂P,(∫ S,tail e S ∂σ e)≤price+(σ e).real {S | ¬mask e S} := by
    filter_upwards [labels] with e rv
    let bad := {S | ¬mask e S}
    let tag := bad.indicator (fun _ => (1:ℝ))
    have pt (S) : tail e S≤price+tag S := by
      by_cases pass : mask e S
      · rw [show tag S=0 from Set.indicator_of_not_mem (show S∉bad from fun h => h pass) _,add_zero]
        have gm := (observed_mask_presentation e.1 (H e) inferInstance (fullTapeComponents e.1 (H e)) inferInstance inferInstance
          S.val ord scan (walk e.1 (H e)) c (d n) q B Δ a₀ C₀ C_m (θ e).1).mp pass
        have ct := center q ⟨qq,measureReal_le_one⟩ Δ a₀ C₀ C_m _ e e.1 (H e) rfl rfl (fun _ => rfl) rv S ord scan (walk e.1 (H e)) gm
        have finite := uniform.2.2 q ⟨qq,measureReal_le_one⟩ _ e.1 rv (H e) S ord scan (walk e.1 (H e)) (θ e).1 (θ e).2 ct gm uniform.2.1
        exact passing_unrestricted_seed_tail e.1 (H e) S ord scan (walk e.1 (H e)) (d n) q c B J K₀ Δ a₀ C₀ C_m (θ e).1 (θ e).2 G C c₇ c₈ v uniform.2.1 vp gm finite
      · rw [show tag S=1 from Set.indicator_of_mem (show S∈bad from pass) _]
        exact (rng e S).2.trans (le_add_of_nonneg_left pn)
    have agg := integral_mono (μ:=σ e) Integrable.of_finite Integrable.of_finite pt
    change (∫ S,tail e S ∂σ e)≤∫ S,price+tag S ∂σ e at agg
    rw [integral_add (integrable_const _) Integrable.of_finite,integral_const,show (∫ S,tag S ∂σ e)=(σ e).real bad from integral_indicator_one MeasurableSet.of_discrete] at agg
    simpa only [measureReal_univ_eq_one,one_smul] using agg
  have int (f : ReferenceInput n → ℝ) (rng : ∀ e,f e∈Set.Icc (0:ℝ) 1) : Integrable f P :=
    (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (.of_forall (fun e => (Real.norm_of_nonneg (rng e).1).le.trans (rng e).2))
  have im := int (fun e => (σ e).real {S | ¬mask e S}) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have pay := integral_mono_ae (int _ bounded) ((integrable_const price).add im) price'
  change (∫ e,∫ S,tail e S ∂σ e ∂P)≤∫ e,price+(σ e).real {S | ¬mask e S} ∂P at pay
  rw [integral_add (integrable_const _) im,integral_const] at pay
  simpa only [measureReal_univ_eq_one,one_smul] using pay
end GTAll.Service
