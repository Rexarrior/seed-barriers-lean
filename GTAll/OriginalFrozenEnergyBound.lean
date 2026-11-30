import GTAll.OriginalFrozenPhase
import GTAll.OriginalPassingPhasePrices

namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy
open Classical
local instance (priority := 2000) energyBoundFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 500000
attribute [local irreducible] frozenPhaseEnergy dirichlet fixedSeedLaw clockProduct originalField manuscriptDeadlineMask retainedMass graphInitial labelOrder graphWalk cube crossesCaps gain u₀ survivalFactor

/-- Uniform bound at a fixed physical environment. A center is needed
only for a passing seed sample. All constants and the large-n threshold
precede the environment, the seed budget, and every traversal choice. -/
theorem physical_frozen_energy_bound {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (t : ℝ) :
    ∃ C>0,∃ c₇>0,∃ c₈>0,∃ A≥0,
    (∀ j : ℕ,Tendsto (fun n : ℕ => (n:ℝ)^j*(C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
      C*exp (-c₈*n/((d n)^4*(log n)^2)))) atTop (𝓝 0)) ∧ ∀ᶠ n : ℕ in atTop,
    ∀ q∈Set.Icc qmin 1,∀ (k : ℕ) (kn : k≤n) (r : Fin n → ℕ), (∀ v,0<r v) →
    ∀ (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (kH F : ℝ),
    let base (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
    let mask (S : ExactSeeds n k) := manuscriptDeadlineMask (base S.val) (order S.val) c (d n) q B C_A a₀ C₀ C_m kH
    let S₂ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let p := d n/n
    let η := C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+C*exp (-c₈*n/((d n)^4*(log n)^2))
    ((∃ S,mask S) → RetainedCenter (((base ∅).slow.card:ℝ)/n) (M₂*p^2)
      (1+p*S₂) (S₂/n) (p^2*S₃) (B*n/(d n)^4) kH F) →
    frozenPhaseEnergy kn r H ord scan walk (d n) q c B J K₀ C_A a₀ C₀ C_m kH F t≤
      A*(log n)^2+2*(n:ℝ)^2*η := by

  obtain ⟨C,Cp,c₇,p₇,c₈,p₈,decay,deadline⟩ := common_deadline_with_decay
    (C₀:=C₀) qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ pos lower upper
  obtain ⟨A,Ap,V,Vp,prices⟩ := original_passing_phase_prices (C₀:=C₀) (a₀:=a₀)
    cp qp Bp (Bp.trans Kp) cm (by linarith only [Jp] : 0≤J) Dp.le largeB pos lower upper
  have edgeRate := (deadline_mask_small_terms 0 pos lower upper).2 1 (by decide)
  simp only [pow_zero,pow_one,mul_one] at edgeRate

  refine ⟨C,Cp,c₇,p₇,c₈,p₈,8*t^2*V*(A+1),by positivity,decay,?_⟩
  filter_upwards [deadline,prices,deadline_uniform_growth 1 zero_lt_one pos lower upper,
    edgeRate.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n dl paid growth half
  intro q qq k kn r rv H inst ord scan walk kH F base order mask S₂ S₃ M₂ p η center

  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*(base ∅).slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/(d n)^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*(d n)^3))⌋₊
  let K := ⌈K₀*n/(q*(d n)^4)⌉₊
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*(d n)^3))
  have large : 1≤ℓ^2 := one_le_pow₀ (by linarith only [growth.2.2.1] : 1≤log (n:ℝ))

  unfold frozenPhaseEnergy
  refine original_normalized_phase kn r rv H ord scan walk cap K τ p η t w α ℓ A V dl.1 half.le
    (by dsimp only [η]; positivity) large Ap.le Vp.le (fun S => decide (mask S)) ?_ ?_
  · rintro ⟨S,yes⟩

    have pass := of_decide_eq_true yes
    exact paid q qq k r rv H S ord scan walk kH F (center ⟨S,pass⟩) pass
  · intro S yes

    have pass := of_decide_eq_true yes
    have succ := dl.2.2 q qq k r rv H S ord scan walk kH F (center ⟨S,pass⟩) pass dl.2.1
    exact physical_deadline_energy_event r H S ord scan walk (d n) q c B J K₀ kH F C c₇ c₈ dl.1 dl.2.1 succ
end GTAll.Service
