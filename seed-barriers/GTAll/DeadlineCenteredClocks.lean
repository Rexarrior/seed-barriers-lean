import GTAll.DeadlineClockMargins
import GTAll.RetainedProjectedCenter

namespace GTAll.Service
open Finset GTAll.Quenched

/-- With the original zero-minimum definition, the uniform quartic envelope
alone pays the three inverse clock budgets, both signed margins and the queue
positivity slack. The hypotheses on scale are purely numerical and independent
of the environment once the envelope constants have been fixed. -/
theorem centered_clock_budgets {H F J ℓ c C A : ℝ} (Hp : 0<H) (lp : 0<ℓ)
    (cp : 0<c) (Cp : 0<C) (Jp : 3≤J) (An : 0≤A) (large : 2≤H/ℓ^2)
    (room : 0≤F-(J+1)*(H/ℓ^2)) (ψ : ℕ → ℝ)
    (envelope : ∀ i : ℕ,(i:ℝ)<F → c*(F-i)^2/H≤ψ i ∧ ψ i≤C*(F-i)^2/H)
    (grow₁ : 2*A≤c*ℓ) (grow₂ : A≤3*c^2/(8*C*(J+2)^2)*ℓ) :
    let Δ := H/ℓ^2
    let l := ⌊F-(J+1)*Δ⌋₊
    let b := ⌊F-J*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    let τ := ∑ i∈range b,(ψ i)⁻¹
    let a := A*(H/ℓ^5)
    let m := c*H/ℓ^4
    let U := ℓ^6/(3*c^2*H)
    let e := ℓ^2/(4*C*(J+2)^2)
    l≤u ∧ 0<u ∧ (u:ℝ)<F ∧ 2*a≤m ∧
      (∀ i<u,m≤ψ i) ∧ prefixSum u l (fun i => ((ψ i)⁻¹)^2)≤U ∧ prefixSum u u (fun i => ((ψ i)⁻¹)^2)≤U ∧
      prefixSum u l (fun i => (ψ i)⁻¹)+(e+2*a*U)≤τ ∧ τ≤prefixSum u u (fun i => (ψ i)⁻¹)-(e+2*a*U) := by
  let Δ := H/ℓ^2
  let l := ⌊F-(J+1)*Δ⌋₊
  let b := ⌊F-J*Δ⌋₊
  let u := ⌈F-(J-1)*Δ⌉₊
  let a := A*(H/ℓ^5)
  have a₀ : 0≤a := mul_nonneg An (by positivity)
  have unit : 0≤H/ℓ^5 := by positivity
  have cost := mul_le_mul_of_nonneg_right grow₂ unit
  have margin : a≤3*c^2/(8*C*(J+2)^2)*H/ℓ^4 := cost.trans_eq (by field_simp; ring)
  have slack : 2*a≤c*H/ℓ^4 := by
    have bound := mul_le_mul_of_nonneg_right grow₁ unit
    convert bound using 1 <;> dsimp only [a] <;> field_simp <;> ring
  have pre := physical_nominal_admission ψ Hp lp Jp cp Cp large room envelope a₀ margin
  obtain ⟨lb,bu,far,_,_,_⟩ := rounded_deadline_rank_geometry large Jp room
  have ub : (u:ℝ)<F := by change Δ≤F-(u:ℝ) at far; change 2≤Δ at large; linarith only [far,large]
  have eq := deadline_prefix_eq_range u b bu.le (fun i => (ψ i)⁻¹)
  refine ⟨(lb.trans bu).le,(Nat.zero_le _).trans_lt bu,ub,slack,pre.1,pre.2.1,pre.2.2.1,?_,?_⟩
  · exact pre.2.2.2.1.trans_eq eq
  · rw [←eq]
    exact pre.2.2.2.2

end GTAll.Service
