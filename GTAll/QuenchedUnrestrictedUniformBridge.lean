import GTAll.QuenchedUnrestrictedPassingBridge
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Energy GTAll.Revealment
open Classical
local instance (priority := 2000) unrestrictedUniformBridgeFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1300000

/-- Uniform physical scalar comparison on the full unrestricted terminal tape for every frozen environment and
every passing exact seed set, before the remaining averages over H and S.
The tail uses the very same η_n as the two-cap clock theorem. -/
theorem uniform_original_unrestricted_scalar_bridge {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ G>0,∃ C>0,∃ c₇>0,∃ c₈>0,
    (∀ j : ℕ,Tendsto (fun n : ℕ => (n:ℝ)^j*(C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
      C*exp (-c₈*n/((d n)^4*(log n)^2)))) atTop (𝓝 0)) ∧ ∀ᶠ n : ℕ in atTop,
    0<d n/n ∧ d n/n<1 ∧ ∀ q∈Set.Icc qmin 1,∀ (k : ℕ) (r : Fin n → ℕ), (∀ i,0<r i) →
    ∀ (H : SimpleGraph {i // r i=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (kH F : ℝ),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ i : H.ConnectedComponent,((members M i).card:ℝ)^2
    let S₃ := ∑ i : H.ConnectedComponent,((members M i).card:ℝ)^3
    let M₂ := ((univ.filter (fun i => r i=2)).card:ℝ)
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*(d n/n)^2) (1+(d n/n)*S₂) (S₂/n) ((d n/n)^2*S₃) (B*n/(d n)^4) kH F →
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m kH →
    ∀ edge : d n/n<1,paperUnrestrictedScalarBridge r H S ord scan walk (d n) q c B J K₀ kH F G C c₇ c₈ edge := by
  obtain ⟨C,Cp,c₇,a₇,c₈,a₈,fast,clock⟩ := common_deadline_with_decay (C₀:=C₀)
    qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ pos lower upper
  obtain ⟨A,Ap,scale⟩ := passing_phase_energy_scale (C_A:=C_A) (a₀:=a₀) (C₀:=C₀)
    cp qp Bp (Bp.trans Kp) cm largeB pos lower upper
  let P₀ := (K₀/qmin+1)*C_A
  let G := 64*A*(J+2)+8*A*P₀^2
  have jp : 0<J+2 := by linarith only [Jp]
  have gp : 0<G := by dsimp only [G]; positivity
  have rates := (deadline_mask_small_terms 0 pos lower upper).2 4 (by decide)
  simp only [pow_zero,mul_one] at rates
  refine ⟨G,gp,C,Cp,c₇,a₇,c₈,a₈,fast,?_⟩
  filter_upwards [clock,scale,printed_inverse_factors (Bp.trans Kp) Dp.le qp pos lower upper,
    deadline_uniform_growth (1/B) (one_div_pos.mpr Bp) pos lower upper,
    rates.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n dl en inv grow thin nz
  refine ⟨dl.1,dl.2.1,?_⟩
  intro q qq k r rv H inst S ord scan walk kH F M order S₂ S₃ M₂ center mask edge
  let p := d n/n
  let K := ⌈K₀*n/(q*(d n)^4)⌉₊
  let ℓ := log n
  let D := C_A*(d n)^2*ℓ
  let H₀ := B*n/(d n)^4
  let α := M₂*p^2*retainedMass (1+p*S₂) (S₂/n*k) (p^2*S₃) F
  let w := sqrt (n/(q*(d n)^3))
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_two.trans_le grow.1
  have lp : 0<ℓ := zero_lt_two.trans_le grow.2.2.1
  have d4 : (d n)^4≤n := by simpa only [one_mul] using ((div_lt_iff₀ np).mp thin).le
  have wide : 1≤H₀/ℓ^2 := by
    have val := mul_le_mul_of_nonneg_left grow.2.2.2.2.2.2.1 Bp.le
    rw [mul_one_div_cancel Bp.ne'] at val
    apply val.trans_eq
    dsimp only [H₀,ℓ]; ring
  have cost := en q qq k r rv H S ord scan walk kH F center mask
  have raw := printed_bridge_numerics (F:=F) (w:=w) (α:=α) (A:=A)
    np dp qp qq.1 qq.2 Bp Kp.le Dp.le Jp lp d4 (sum_nonneg (fun _ _ => by positivity) : 0≤S₃) Ap.le
    center.2.1 wide cost
  have size (i : H.ConnectedComponent) : ((members M i).card:ℝ)≤D := by
    simpa only [D,ℓ,Fintype.card_fin] using mask.2.2.2.2.1 i
  apply assemble_unrestricted_scalar_bridge r H S ord scan walk (d n) q c B J K₀ kH F G C c₇ c₈ D dl.1 edge
    (dl.2.2 q qq k r rv H S ord scan walk kH F center mask edge) size _ raw.1 raw.2.1 (Nat.floor_mono center.2.1.2) raw.2.2.2
  intro i
  exact (inv q qq.1).2 _ _ (size i) (by have h := raw.2.2.1; change ⌊F⌋₊≤2*K; change ⌊F⌋₊≤K at h; omega)
end GTAll.Service
