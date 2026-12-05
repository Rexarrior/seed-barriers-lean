import GTAll.QuenchedReadScale
import GTAll.OriginalPassingEnergyScale
import GTAll.QueueGraphProfile
namespace GTAll.Service
open Finset Real GTAll.Quenched GTAll.Clocks
open Classical
local instance (priority := 2000) passingReadFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- On a physical passing sample the true private budget is at most
three retained horizons. Both rounded caps and every component diameter
therefore pay the printed revealment price uniformly in the sample. -/
theorem physical_passing_read_price {n k : ℕ} (r : Fin n → ℕ) (rv : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    {qmin q c d B K₀ C_A a₀ C₀ C_m kH F : ℝ} (dg : 2≤d) (lg : 2≤log n) (growth : d^4≤n)
    (qp : 0<qmin) (hq : qmin≤q) (cp : 0<c) (Bn : 0≤B) (kn : 0≤K₀) (ca : 0≤C_A) (cm : 1≤C_m) :
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let p := d/n
    let ρ := retainedMass (1+p*S₂) (S₂/n*kH) (p^2*S₃) F
    let ℓ := log n
    let D := C_A*d^2*ℓ
    let cap := ⌊(1-4/ℓ^2)*min ρ (c*n/(q*d^3))⌋₊
    let K := ⌈K₀*n/(q*d^4)⌉₊
    let γ := (k:ℝ)/n
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*p^2) (1+p*S₂) (S₂/n) (p^2*S₃) (B*n/d^4) kH F →
    manuscriptDeadlineMask M order c d q B C_A a₀ C₀ C_m kH →
    (∀ i,((ordinaryBlock r H i).card:ℝ)≤D) ∧ (k:ℝ)≤(3*B)*n/d^4 ∧
    2*(γ+(cap.choose 2:ℝ)*p^2)+D*(γ+K*p)≤
      (2*(3*B+(c/qmin)^2)+C_A*(3*B+K₀/qmin+1))*(ℓ/d) := by
  intro M order S₂ S₃ M₂ p ρ ℓ D cap K γ center mask
  have dp : 0<d := zero_lt_two.trans_le dg
  have np : 0<(n:ℝ) := (pow_pos dp 4).trans_le growth
  have d1 : 1≤d := by linarith only [dg]
  have l1 : 1≤ℓ := by linarith only [lg]
  let M₁ := ((univ.filter (fun v => r v=1)).card:ℝ)
  obtain ⟨rows,_,_,count,_,_,_,diam,_⟩ := physical_mask_inputs r rv H S ord scan walk cp dp mask
  have z : 0≤M₁ := Nat.cast_nonneg _
  have low : 1/2≤(M.slow.card:ℝ)/n := by
    apply (le_div_iff₀ np).mpr
    have cnt : M₁*(d/n)≤1 := sub_nonneg.mp count
    have nd : M₁*d≤n := by
      rw [←mul_div_assoc] at cnt
      simpa only [one_mul] using (div_le_iff₀ np).mp cnt
    rw [rows]
    nlinarith only [nd,mul_le_mul_of_nonneg_left dg z]
  have kbound := mul_le_mul_of_nonneg_right low center.1
  have zero := center.2.2.1
  change ((M.slow.card:ℝ)/n)*kH+(M₂*p^2)*ρ^2/2-F=0 at zero
  have knum : kH≤2*(B*n/d^4) := by
    have term : 0≤(M₂*p^2)*ρ^2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    linarith only [kbound,zero,center.2.1.2,term]
  have card : S.val.card=k := (Finset.mem_powersetCard.mp S.property).2
  have gap := mask.2.2.2.2.2.2.2.2.1
  change |(S.val.card:ℝ)-kH|≤(B*(Fintype.card (Fin n))/d^4/(log (Fintype.card (Fin n)))^5)/C_m at gap
  rw [Fintype.card_fin,card] at gap
  have limit := gap.trans ((div_le_self (by positivity) cm).trans (div_le_self (by positivity) (one_le_pow₀ l1)))
  have budget : (k:ℝ)≤(3*B)*n/d^4 := by
    have hi := (abs_le.mp limit).2
    rw [show (3*B)*(n:ℝ)/d^4=3*(B*n/d^4) by ring]
    linarith only [hi,knum]
  have caps := revealment_rounded_caps (ρ:=ρ) np dp qp hq cp.le kn lg
  refine ⟨fun i => ?_,budget,original_read_price_scale d1 l1 growth (by positivity) ca le_rfl budget caps.1 caps.2⟩
  rw [←graph_members_ordinary_block r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none i]
  exact diam i
end GTAll.Service
