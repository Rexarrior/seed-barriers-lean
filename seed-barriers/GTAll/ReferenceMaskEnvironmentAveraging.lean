import GTAll.ReferenceFailureIntegralSplit
import GTAll.ObservedComponentPresentations
import GTAll.ReferenceFrozenSeedPaid
import GTAll.ReferenceRefinedSeedCount
import GTAll.ReferenceRefinedSeedProfile

namespace GTAll.Service
open MeasureTheory Finset Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path
open Classical
attribute [local instance] frozenMaskSeedSpace frozenMaskSeedDiscrete
attribute [local instance 2000] frozenMaskFinEq
attribute [local irreducible] manuscriptDeadlineMask ordinaryPower ordinaryBlock profileError
attribute [local irreducible] graphInitial graphModel graphWalk
attribute [local irreducible] seeds running
set_option maxHeartbeats 1200000

private noncomputable def frozenAbstractComponents {n : ℕ} (r : Fin n → ℕ)
    (H : SimpleGraph (Ordinary r)) : Fintype H.ConnectedComponent := inferInstance

/-- Average the actual mask over both seed and graph randomness. The
environment assumptions here are the separate observable inequalities,
which the caller can establish on the original graph/threshold law.
Neither conditional seed error nor a tail of the mask itself is an input. -/
theorem mask_failure_from_environment_tests {d : ℕ → ℝ} {c B a₀ C₀ C C_m C_A : ℝ}
    (cp : 0<c) (Bp : 0<B) (Cn : 0≤C₀) (mp : 0<C_m)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (k : ∀ n,ReferenceInput n → ℕ) (kn : ∀ n z,k n z≤n) (kH : EnvironmentPoint → ℝ)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let P := referenceEnvironmentLaw ν μ
    let H (e : EnvironmentPoint) := (graph e.2.2).induce {v | e.2.1 v=1}
    let q n := (ν n).real {2}
    let h₀ (n : ℕ) := B*n/(d n)^4
    let A₀ (n : ℕ) := h₀ n/(log n)^5
    let σ (e : EnvironmentPoint) := seeds (V:=Fin e.1) (k e.1 e.2) (by simpa only [Fintype.card_fin] using kn e.1 e.2)
    let mask (e : EnvironmentPoint) (S : Finset (Fin e.1)) :=
      manuscriptDeadlineMask (graphModel e.2.1 (H e) S (fun _ => 0) (labelOrder (scan e.1))
        (graphWalk e.2.1 (H e) (walk e.1 e.2.1 (H e))) e.1 (e.1+1) none)
        (graphInitial e.2.1 (H e) S (labelOrder (ord e.1))) c (d e.1) (q e.1) B C_A a₀ C C_m (kH e)
    (∀ᶠ e : EnvironmentPoint in environmentFilter P,
      (H e)∈earlyEnvironmentGate e.2.1 c (d e.1) (q e.1) C_A ∧
      (∀ v,0<e.2.1 v) ∧ (k e.1 e.2:ℝ)≤C₀*e.1/(d e.1)^4 ∧
      |empiricalAtom 1 e-e.1*((1-c/d e.1)/d e.1)|≤a₀*e.1/(C*(d e.1)^2*(log e.1)^2) ∧
      |empiricalPower 2 e/e.1-1/c|≤a₀/(log e.1)^2 ∧
      |empiricalAtom 2 e/(e.1*q e.1)-1|≤a₀/(log e.1)^2 ∧ |(k e.1 e.2:ℝ)-kH e|≤A₀ e.1/C_m) →
    Tendsto (fun n => ∫ z,(σ ⟨n,z⟩).real {S | ¬mask ⟨n,z⟩ S} ∂P n) atTop (𝓝 0) := by
  intro P H q h₀ A₀ σ mask good
  let L (e : EnvironmentPoint) := univ.filter (fun v => 2≤e.2.1 v)
  let G n := {z : ReferenceInput n | H ⟨n,z⟩∈earlyEnvironmentGate z.1 c (d n) (q n) C_A ∧
    (∀ v,0<z.1 v) ∧ (k n z:ℝ)≤C₀*n/(d n)^4 ∧
    |empiricalAtom 1 ⟨n,z⟩-n*((1-c/d n)/d n)|≤a₀*n/(C*(d n)^2*(log n)^2) ∧
    |empiricalPower 2 ⟨n,z⟩/n-1/c|≤a₀/(log n)^2 ∧
    |empiricalAtom 2 ⟨n,z⟩/(n*q n)-1|≤a₀/(log n)^2 ∧ |(k n z:ℝ)-kH ⟨n,z⟩|≤A₀ n/C_m}
  let fail (e : EnvironmentPoint) := (σ e).real {S | ¬mask e S}
  let profile (e : EnvironmentPoint) := (σ e).real {S | (d e.1)*A₀ e.1/C_m≤
    running (profileError (ordinaryBlock e.2.1 (H e)) (d e.1/e.1) ((k e.1 e.2:ℝ)/e.1) S) ⌊h₀ e.1⌋₊}
  have gatePrice : Tendsto (fun n => (P n).real (G n)ᶜ) atTop (𝓝 0) := good
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have third : 0<ε/3 := by positivity
  have seed := original_refined_seed_count Bp Cn mp pos lower upper (ε/3) third
  have prof := original_refined_seed_profile cp Bp Cn mp pos lower upper (ε/3) third
  filter_upwards [edge,pos,seed,prof,gatePrice.eventually (gt_mem_nhds third),eventually_gt_atTop (0:ℕ)]
    with n ed dp seedPaid profilePaid outside nz
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have one : d n/n≤1 := by rw [←ed]; exact measureReal_le_one
  have pro := profilePaid n (ν n) (μ n) ed one (k n) (kn n) (G n) (fun z hz =>
    ⟨hz.1.1,hz.1.2.1.2,hz.1.2.2.1.2,hz.2.2.1⟩)
  have dec : @frozenMaskFinEq n=instDecidableEqFin n := Subsingleton.elim _ _
  have profilePrice : (∫ z in G n,profile ⟨n,z⟩ ∂P n)<ε/3 := by
    dsimp only [profile,σ,q,A₀,h₀,P,H,referenceEnvironmentLaw]
    simp only [dec] 
    exact pro
  have bound (z) (hz : z∈G n) : fail ⟨n,z⟩≤ε/3+profile ⟨n,z⟩ := by
    obtain ⟨gate,positive,budget,l₁,sus,l₂,center⟩ := hz
    have room : ((L ⟨n,z⟩)ᶜ.card:ℝ)≤n/d n := by
      have equal : (L ⟨n,z⟩)ᶜ=univ.filter (fun i => z.1 i=1) := by
        ext v
        simp only [L,mem_compl,mem_filter,mem_univ,true_and]
        have := positive v
        omega
      have id : ((univ.filter (fun i => z.1 i=1)).card:ℝ)=(Fintype.card (Ordinary z.1):ℝ) :=
        (congrArg (fun k : ℕ => (k:ℝ)) (Fintype.card_subtype (fun i => z.1 i=1))).symm
      rw [equal,id]
      have sl := (abs_le.mp gate.1).1
      have gap : 0≤1-(Fintype.card (Ordinary z.1):ℝ)*(d n/n) :=
        nonneg_of_mul_nonneg_right (by linarith only [sl,cp] : 0≤d n*(1-(Fintype.card (Ordinary z.1):ℝ)*(d n/n))) dp
      apply (le_div_iff₀ dp).mpr
      have near : (Fintype.card (Ordinary z.1):ℝ)*(d n/n)≤1 := by linarith only [gap]
      rw [←mul_div_assoc] at near
      simpa only [one_mul] using (div_le_iff₀ np).mp near
    have price := seed_paid_frozen_mask_failure z.1 (H ⟨n,z⟩) (k n z) (kn n z) (ord n) (scan n)
      (walk n z.1 (H ⟨n,z⟩)) (d n) c (q n) B C_A a₀ C C_m (kH ⟨n,z⟩) gate l₁ sus l₂ center (ε/3)
    have room' := room
    simp only [dec] at room'
    have scr := (seedPaid (k n z) (kn n z) (L ⟨n,z⟩) budget room').le
    have counts : _ := scr
    simp only [←dec] at counts
    have localBound := price counts
    refine (le_trans ?_ localBound).trans ?_
    · refine measureReal_mono ?_ (measure_ne_top _ _)
      intro S miss hit
      apply miss
      exact (observed_mask_presentation z.1 (H ⟨n,z⟩) (frozenAbstractComponents z.1 (H ⟨n,z⟩)) inferInstance
        inferInstance inferInstance S (ord n) (scan n) (walk n z.1 (H ⟨n,z⟩)) c (d n) (q n) B C_A a₀ C C_m (kH ⟨n,z⟩)).mp hit
    · apply add_le_add_left
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro S h
      exact h.trans_eq (observed_running_presentation z.1 (H ⟨n,z⟩) (frozenAbstractComponents z.1 (H ⟨n,z⟩)) inferInstance
        inferInstance inferInstance S (d n/n) ((k n z:ℝ)/n) ⌊h₀ n⌋₊)
  have paid := integrated_seed_failure_split (P n) (G n) (fun z => fail ⟨n,z⟩) (fun z => profile ⟨n,z⟩)
    (ε/3) third.le (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) bound
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => measureReal_nonneg))]
  change (∫ z,fail ⟨n,z⟩ ∂P n)<ε
  exact paid.trans_lt (by linarith only [profilePrice,outside])
end GTAll.Service
