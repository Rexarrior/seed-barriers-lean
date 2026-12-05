import GTAll.DeadlineRoundedClocks

namespace GTAll.Service
open Finset

/-- The squared reciprocal budget and the margin on each rounded nominal block
give all four original clock admission inequalities at the common time. The
auxiliary error e uses half the block margin. -/
theorem physical_nominal_admission (ψ : ℕ → ℝ) {F J H ℓ c C a : ℝ} (Hp : 0<H) (lp : 0<ℓ)
    (Jp : 3≤J) (cp : 0<c) (Cp : 0<C) (large : 2≤H/ℓ^2) (room : 0≤F-(J+1)*(H/ℓ^2))
    (bounds : ∀ i : ℕ,(i:ℝ)<F → c*(F-i)^2/H≤ψ i ∧ ψ i≤C*(F-i)^2/H)
    (_an : 0≤a) (small : a≤(3*c^2/(8*C*(J+2)^2))*H/ℓ^4) :
    let Δ := H/ℓ^2
    let l := ⌊F-(J+1)*Δ⌋₊
    let b := ⌊F-J*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    let τ := prefixSum u b (fun i => (ψ i)⁻¹)
    let m := c*H/ℓ^4
    let U := ℓ^6/(3*c^2*H)
    let e := ℓ^2/(4*C*(J+2)^2)
    (∀ i<u,m≤ψ i) ∧ prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U ∧ prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U ∧
      prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ ∧ τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U) := by
  let Δ := H/ℓ^2
  let l := ⌊F-(J+1)*Δ⌋₊
  let b := ⌊F-J*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  let U := ℓ^6/(3*c^2*H)
  let e := ℓ^2/(4*C*(J+2)^2)
  have jp : 0<J+2 := by linarith
  have eq₁ : c*Δ^2/H=c*H/ℓ^4 := by dsimp [Δ]; field_simp; ring
  have eq₂ : (H/c)^2/(3*Δ^3)=U := by dsimp [U,Δ]; field_simp; ring
  have eq₃ : H/(2*C*(J+2)^2*Δ)=2*e := by dsimp [e,Δ]; field_simp; ring
  have clock := rounded_nominal_windows ψ large Jp room Hp cp Cp bounds
  change (∀ i≤u,c*Δ^2/H≤ψ i) ∧ prefixSum u u _≤(H/c)^2/(3*Δ^3) ∧
    prefixSum u l _+H/(2*C*(J+2)^2*Δ)≤prefixSum u b _ ∧
    prefixSum u b _+H/(2*C*(J+2)^2*Δ)≤prefixSum u u _ at clock
  rw [eq₁,eq₂,eq₃] at clock
  have lu : l≤u := by obtain ⟨lb,bu,_,_,_,_⟩ := rounded_deadline_rank_geometry large Jp room; exact (lb.trans bu).le
  have costs : prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤prefixSum u u (fun i => ((ψ i)⁻¹)^2) := by
    unfold prefixSum
    apply sum_le_sum_of_subset_of_nonneg
    · intro i mem
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2.trans_le lu⟩
    · intro i _ _; positivity
  have paid : 2*a*U≤e := by
    have uv : 0≤2*U := by dsimp [U]; positivity
    apply (show 2*a*U=a*(2*U) by ring).le.trans
    apply (mul_le_mul_of_nonneg_right small uv).trans_eq
    dsimp [U,e]; field_simp; ring
  refine ⟨fun i hi => clock.1 i hi.le,costs.trans clock.2.1,clock.2.1,?_,?_⟩
  · linarith only [clock.2.2.1,paid]
  · linarith only [clock.2.2.2,paid]

end GTAll.Service
