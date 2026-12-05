import GTAll.QuenchedOriginalIntegratedVariance
import GTAll.QuenchedPassingReadPrice
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy
open Classical
local instance (priority := 2000) frozenFourierFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance fourierExactMeas {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance fourierExactDisc {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1200000

/-- Complex graph variance of the original seed-averaged physical phase,
at each fixed environment, with physical delays outside the variance. -/
noncomputable def frozenPhaseVariance {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F t : ℝ) : ℝ :=
  let base (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
  let m : ExactSeeds n k → Bool := fun S => decide (manuscriptDeadlineMask (base S.val) (order S.val) c d q B C_A a₀ C₀ C_m kH)
  let p := d/n
  let S₂ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^2
  let S₃ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^3
  let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*(base ∅).slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/d^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
  let I := randomEdges (M ∅).slow
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*d^3))
  ∫ ω,varianceC (fun _ : ↥I => p) (fun b => ∫ S,if m S then
    unitPhase t w (originalField (withDelay (M S.val) ω) (order S.val) (liftFree I b) τ p α) else 1 ∂fixedSeedLaw kn) ∂clockProduct n


private theorem constant_graph_variance {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) (hp : 0<p) (h1 : p<1) :
    varianceC (fun _ : I => p) (fun _ => (1:ℂ))=0 := by
  rw [varianceC,complex_mean_cube _ (fun _ => ⟨hp,h1⟩)]
  simp [GTAll.Revealment.expect]

/-- At every original observed environment, the two-cap deadline pays
the entire approximation error of the finite Fourier algorithm. The
bound is uniform over k, the environment and the positive cutoff j. -/
theorem frozen_original_fourier_bound {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) (t : ℝ) :
    ∃ C>0,∃ c₇>0,∃ c₈>0,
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
    ∀ m : ℕ,0<m →
    frozenPhaseVariance kn r H ord scan walk (d n) q c B J K₀ C_A a₀ C₀ C_m kH F t≤
      m*(m+1:ℝ)*((2*(3*B+(c/qmin)^2)+C_A*(3*B+K₀/qmin+1))*(log n/d n))+8*η+
      frozenPhaseEnergy kn r H ord scan walk (d n) q c B J K₀ C_A a₀ C₀ C_m kH F t/(m+1) := by
  obtain ⟨C,Cp,c₇,p₇,c₈,p₈,decay,deadline⟩ := common_deadline_with_decay
    (C₀:=C₀) qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ pos lower upper
  have rate := (deadline_mask_small_terms 0 pos lower upper).2 4 (by decide)
  simp only [pow_zero,mul_one] at rate
  refine ⟨C,Cp,c₇,p₇,c₈,p₈,decay,?_⟩
  filter_upwards [deadline,deadline_uniform_growth 1 zero_lt_one pos lower upper,eventually_gt_atTop (0:ℕ),
    rate.eventually (gt_mem_nhds zero_lt_one)] with n dl grow nz smallD
  intro q qq k kn r rv H inst ord scan walk kH F base order mask S₂ S₃ M₂ p η center m mp
  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*(base ∅).slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/(d n)^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*(d n)^3))⌋₊
  let K := ⌈K₀*n/(q*(d n)^4)⌉₊
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*(d n)^3))
  let D := C_A*(d n)^2*ℓ
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_two.trans_le grow.1
  have lg : 0≤ℓ := (by norm_num : (0:ℝ)≤2).trans grow.2.2.1
  have d4 : (d n)^4≤n := by
    have h := (div_lt_iff₀ np).mp smallD
    linarith only [h]
  have en : 0≤η := by dsimp only [η]; positivity
  by_cases existsPass : ∃ S,mask S
  · obtain ⟨S,passing⟩ := existsPass
    have ctr := center ⟨S,passing⟩
    have read := physical_passing_read_price r rv H S ord scan walk grow.1 grow.2.2.1 d4 qp qq.1 cp Bp.le
      (Bp.trans Kp).le Dp.le cm ctr passing
    have size : (∃ S : ExactSeeds n k,decide (mask S)=true) → ∀ i,((ordinaryBlock r H i).card:ℝ)≤D := fun _ => read.1
    have bound := original_clock_integrated_variance kn r rv H ord scan walk cap K τ (fun S => decide (mask S))
      dl.1 dl.2.1 (by dsimp only [D]; positivity) en size t w α m mp (fun s yes => by
        have pass := of_decide_eq_true yes
        exact physical_deadline_energy_event r H s ord scan walk (d n) q c B J K₀ kH F C c₇ c₈ dl.1 dl.2.1
          (dl.2.2 q qq k r rv H s ord scan walk kH F ctr pass dl.2.1))
    apply bound.2.trans
    exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left read.2.2 (by positivity)) _) _
  · have empty (S : ExactSeeds n k) : decide (mask S)=false := decide_eq_false (fun h => existsPass ⟨S,h⟩)
    haveI : IsProbabilityMeasure (fixedSeedLaw kn) := by unfold fixedSeedLaw; infer_instance
    unfold frozenPhaseVariance frozenPhaseEnergy
    change (∫ ω : Fin n → ℝ,varianceC (fun _ => p) (fun b => ∫ S : ExactSeeds n k,
      if decide (mask S) then _ else (1:ℂ) ∂fixedSeedLaw kn) ∂clockProduct n)≤
      m*(m+1:ℝ)*((2*(3*B+(c/qmin)^2)+C_A*(3*B+K₀/qmin+1))*(ℓ/d n))+8*η+
      (∫ ω : Fin n → ℝ,dirichlet (fun _ => p) (fun b => ∫ S : ExactSeeds n k,
      if decide (mask S) then _ else (1:ℂ) ∂fixedSeedLaw kn) ∂clockProduct n)/(m+1)
    simp only [empty,Bool.false_eq_true,if_false,integral_const,measureReal_univ_eq_one,one_smul,
      constant_graph_variance p dl.1 dl.2.1,constant_phase_zero,integral_zero,zero_div,add_zero]
    have knn := (Bp.trans Kp).le
    have cf : 0≤2*(3*B+(c/qmin)^2)+C_A*(3*B+K₀/qmin+1) := by positivity
    exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg cf (div_nonneg lg dp.le))) (mul_nonneg (by norm_num) en)
end GTAll.Service
