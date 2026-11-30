import GTAll.QuenchedObservedUnrestrictedTail
import GTAll.QuenchedPrintedMaskProbability
import GTAll.QuenchedTerminalScalarStrip
import GTAll.QuenchedExactPrivateSeeds
namespace GTAll.Service
open Finset Set MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Rows GTAll.Revealment GTAll.Clocks
open Classical
attribute [local instance 2000] originalPhaseBridgeFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
attribute [local irreducible] unrestrictedSeedTail selectedCenter projectedCoefficients manuscriptDeadlineMask graphModel graphInitial graphWalk
set_option maxHeartbeats 2200000

/-- The original physical scalar agrees, at a vanishing deterministic tolerance,
with the unrestricted terminal reference at the actual empirical coefficients.
A failed seed contributes its probability under the same private uniform law. -/
theorem printed_unrestricted_scalar_tail_vanishes {d : ℕ → ℝ} {qmin c L κ B J K₀ a₀ C₀ C_m : ℝ} (x : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (reach : 8*c*(L+1)≤B) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀)
    (ap : 0<a₀) (small : a₀≤1/64) (smallc : c*a₀≤1/64) (Cp : 0<C₀) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let P := referenceEnvironmentLaw ν μ
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let q n := (ν n).real {2}
    let θ (i : EnvironmentPoint) := selectedCenter (projectedCoefficients c (d i.1) (q i.1) i) i.1 (d i.1) B
    let g n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let k n := min ⌊center n+x*w n⌋₊ n
    let σ n := fixedSeedLaw (show k n≤n from min_le_right _ _)
    let Δ := 4*((21:ℝ)+1)/(c/2)^2
    let u (n : ℕ) := sqrt (1/log n+log n/d n)
    let T (i : EnvironmentPoint) (S : ExactSeeds i.1 (k i.1)) := if hp : d i.1/i.1<1 then
      unrestrictedSeedTail i.2.1 (H i) S (ord i.1) (scan i.1) (walk i.1 i.2.1 (H i)) (d i.1) (q i.1) c B J K₀ Δ a₀ C₀ C_m
        (θ i).1 (θ i).2 (u i.1) hp else 0
    Tendsto (fun n => ∫ e,∫ S,T ⟨n,e⟩ S ∂σ n ∂P n) atTop (𝓝 0) := by
  intro P H q θ g center w k σ Δ u T
  let m (i : EnvironmentPoint) (S : Finset (Fin i.1)) := manuscriptDeadlineMask
    (graphModel i.2.1 (H i) S (fun _ => 0) (labelOrder (scan i.1)) (graphWalk i.2.1 (H i) (walk i.1 i.2.1 (H i))) i.1 (i.1+1) none)
    (graphInitial i.2.1 (H i) S (labelOrder (ord i.1))) c (d i.1) (q i.1) B Δ a₀ C₀ C_m (θ i).1
  have km n : k n≤n := min_le_right _ _
  let σ₀ n := seeds (V:=Fin n) (k n) (by simpa only [Fintype.card_fin] using km n)
  have bad := private_mask_at_printed_window_budget c qmin L B κ x 21 a₀ C₀ C_m (by norm_num) ap Cp (by linarith only [cm])
    cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge ord scan walk
  change Tendsto (fun n => ∫ e,(σ₀ n).real {S | ¬m ⟨n,e⟩ S} ∂P n) atTop (𝓝 0) at bad
  have paid (i : EnvironmentPoint) : (σ i.1).real {S | ¬m i S.val}=(σ₀ i.1).real {S | ¬m i S} := by
    have pr : (σ i.1).map Subtype.val=σ₀ i.1 := actual_private_seed_measure (km i.1)
    rw [←pr,map_measureReal_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    rfl
  have htol := explicit_scalar_bridge_tolerance pos lower upper
  obtain ⟨G,_,C,_,c₇,_,c₈,_,decay,rows⟩ := original_unrestricted_scalar_tail_averaged (A:=21) (C₀:=C₀)
    qp cp Bp Jp Kp (by norm_num) small smallc cm largeB chooseJ pos lower upper
  have η := decay 0
  simp only [pow_zero,one_mul] at η
  have lim := ((htol.2.2.const_mul G).add η).add bad
  simp only [mul_zero,add_zero] at lim
  apply squeeze_zero' (.of_forall (fun n => integral_nonneg (fun e => integral_nonneg (fun S => by
    dsimp only [T]; split <;> first | exact (unrestricted_seed_tail_range ..).1 | exact le_rfl)))) _ lim
  filter_upwards [rows,atoms,htol.2.1] with n row a up
  have zero : ν n {0}=0 := (ENNReal.toReal_eq_zero_iff _).mp a.1 |>.resolve_right (measure_ne_top _ _)
  have supp : ∀ᵐ j ∂ν n,0<j := ae_iff_of_countable.mpr fun j hj => Nat.pos_of_ne_zero (fun eq => hj (eq ▸ zero))
  obtain ⟨hp,est⟩ := row ν μ supp a.2.2 (fun _ _ => k n) (fun _ _ => km n) (ord n) (scan n) (walk n) (u n) up
  have mb : (∫ e,(σ n).real {S | ¬m ⟨n,e⟩ S.val} ∂P n)=∫ e,(σ₀ n).real {S | ¬m ⟨n,e⟩ S} ∂P n :=
    integral_congr_ae (.of_forall (fun e => paid ⟨n,e⟩))
  rw [←mb]
  simpa only [T,dif_pos hp,m,Δ,H,θ,P,q,σ,u,mul_div_assoc] using est
end GTAll.Service
