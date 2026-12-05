import GTAll.OriginalPassingContraction
import GTAll.OriginalPassingEnergyScale
import GTAll.OriginalInverseClockFactor
import GTAll.OriginalPhaseAdmissibility

namespace GTAll.Service
open Finset Filter Topology Real GTAll.Quenched
open Classical
local instance (priority := 2000) priceFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1000000

/-- All finite price inputs on one passing mask, with the same empirical center, source caps and physical coefficient. -/
theorem original_passing_phase_prices {d : ℕ → ℝ} {c qmin B J K₀ C_A a₀ C₀ C_m : ℝ}
    (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (Kp : 0<K₀) (cm : 1≤C_m) (Jp : 0≤J) (ca : 0≤C_A) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ A>0,∃ V>0,∀ᶠ n : ℕ in atTop,∀ q∈Set.Icc qmin 1,∀ (k : ℕ) (r : Fin n → ℕ), (∀ v,0<r v) →
    ∀ (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (kH F : ℝ),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let p := d n/n
    let s := 1+p*S₂
    let t := p^2*S₃
    let ρ := retainedMass s (S₂/n*kH) t F
    let ℓ := log n
    let Δ := B*n/(d n)^4/ℓ^2
    let ψ (i : ℕ) := kH*M.slow.card/n+M₂*p^2*(retainedMass s (S₂/n*kH) t i)^2/2-i
    let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
    let b := ⌊(1-4/ℓ^2)*min ρ (c*n/(q*(d n)^3))⌋₊
    let K := ⌈K₀*n/(q*(d n)^4)⌉₊
    let capped := graphModel r H ∅ (fun _ => 0) (labelOrder scan) (graphWalk r H walk) b K (some τ)
    let g := gain capped p
    let U := u₀ capped p
    let α := M₂*p^2*retainedMass s (S₂/n*k) t F
    let w := sqrt (n/(q*(d n)^3))
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*p^2) s (S₂/n) t (B*n/(d n)^4) kH F →
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m kH →
    0<b ∧ 0≤τ ∧ 0<1-(1+U)*g ∧ g*(b+U*K)/(1-(1+U)*g)≤A*K*ℓ^2 ∧
    α^2*p*S₃*K/w^2≤V ∧ ∀ j,(GTAll.Energy.survivalFactor p (members capped j).card (2*K))⁻¹≤2 := by
  let hi := 1+2/c
  have hip : 0<hi := by dsimp only [hi]; positivity
  obtain ⟨A,Ap,contraction⟩ := passing_original_contraction (C_A:=C_A) (a₀:=a₀) (C₀:=C₀) (C_m:=C_m) cp qp Bp Kp largeB pos lower upper
  obtain ⟨V,Vp,pref⟩ := passing_phase_energy_scale (C_A:=C_A) (a₀:=a₀) (C₀:=C₀) cp qp Bp Kp cm largeB pos lower upper
  obtain ⟨_,_,_,_,_,_,_,_,geo⟩ := uniform_retained_centers cp qp Bp largeB pos lower upper
  have inv := GTAll.Energy.printed_inverse_factors Kp ca qp pos lower upper
  have fit := phase_admissibility_scales cp hip pos lower upper
  refine ⟨A,Ap,V,Vp,?_⟩
  filter_upwards [geo,contraction,pref,inv,fit,deadline_uniform_growth 3 (by norm_num) pos lower upper,
    eventually_gt_atTop (0:ℕ)] with n centers pay size inverse cap grow nz
  intro q qq k r rv H inst S ord scan walk kH F M order S₂ S₃ M₂ p s t ρ ℓ Δ ψ τ b K capped g U α w center mask
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_two.trans_le grow.1
  have rp := qp.trans_le qq.1
  have margin := pay q qq k r rv H S ord scan walk kH F center mask
  have scale := size q qq k r rv H S ord scan walk kH F center mask
  obtain ⟨rows,_,_,count,sus,third,two,diam,_,_⟩ := physical_mask_inputs r rv H S ord scan walk cp dp mask
  let M₁ := ((univ.filter fun v => r v=1).card:ℝ)
  have hcen : RetainedCenter (((n:ℝ)-M₁)/n) (M₂*p^2) s (S₂/n) t (B*n/(d n)^4) kH F := by
    rw [show (n:ℝ)-M₁=(M.slow.card:ℝ) from rows.symm]; exact center
  obtain ⟨k',F',_,uniq,_,_,_,_,stat,slope,top,_⟩ := centers q M₁ M₂ S₂ S₃ qq.1 qq.2
    (Nat.cast_nonneg _) count two sus third
  obtain ⟨rfl,rfl⟩ := uniq kH F hcen
  have pop : M₂≤n := by
    dsimp only [M₂]
    exact_mod_cast (show (univ.filter (fun v : Fin n => r v=2)).card≤n by simpa only [card_univ,Fintype.card_fin] using card_filter_le univ (fun v : Fin n => r v=2))
  have admiss := cap q M₂ (s-t*F) rp qq.2 (Nat.cast_nonneg _) pop top
  have L3 : 3≤ℓ := grow.2.2.2.1
  have lp : 0<ℓ := by linarith only [L3]
  have dn : 0≤Δ := by dsimp only [Δ]; positivity
  have sl : 0≤s-t*F := (by positivity : 0≤(1/(2*c)/2)*d n).trans slope
  have both := phase_cap_and_time center stat (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) sl admiss.1 L3 admiss.2 Jp dn
  have times (i : ℕ) : ψ i=retainedQueue (((M.slow.card:ℝ)/n)*kH) (M₂*p^2) s (S₂/n*kH) t i := by
    dsimp only [ψ,retainedQueue]; ring
  have time : 0≤τ := by dsimp only [τ]; simp_rw [times]; exact both.2
  refine ⟨both.1,time,(by positivity : 0<2/ℓ^2).trans_le margin.1,margin.2,scale,?_⟩
  intro j
  exact (inverse q qq.1).2 _ _ (diam j) le_rfl

end GTAll.Service
