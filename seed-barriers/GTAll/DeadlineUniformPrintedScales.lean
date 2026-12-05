import GTAll.DeadlinePrintedClockScales
import GTAll.DeadlineUniformRanks
import GTAll.RetainedUniformCenter

namespace GTAll.Service
open Finset Filter Topology Real Set GTAll.Quenched

/-- All estimates in eq:qc-clockscales at the actual stationary budget and
rank. The constants and index threshold are uniform over the entire projected
coefficient rectangle, before the environment and its two center coordinates. -/
theorem deadline_uniform_printed_scales {d : ℕ → ℝ} {c qmin B J : ℝ}
    (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (Jp : 3≤J) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ b>0,∃ C>0,∀ᶠ n : ℕ in atTop,∀ q M₁ M₂ S₂ S₃ k F : ℝ,
    qmin≤q → q≤1 → 0≤M₁ → 0≤1-M₁*(d n/n) → M₂∈Set.Icc (n*q/2) (3*n*q/2) →
    S₂∈Set.Icc (n/(2*c)) (2*n/c) → S₃∈Set.Icc (n*(d n)^2/(2*c^3)) (2*n*(d n)^2/c^3) →
    let H := B*n/(d n)^4
    let ℓ := log n
    let Δ := H/ℓ^2
    let v := M₂*(d n/n)^2
    let s := 1+(d n/n)*S₂
    let t := (d n/n)^2*S₃
    let γ := S₂/n
    let L := ((n:ℝ)-M₁)/n
    let ψ (i : ℕ) := retainedQueue (L*k) v s (γ*k) t i
    let u := ⌈F-(J-1)*Δ⌉₊
    let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
    let m := (range (u+1)).inf' ⟨u,mem_range.mpr (Nat.lt_succ_self u)⟩ ψ
    RetainedCenter L v s γ t H k F →
      ℓ^2/(2*C*(J+2)^2)≤τ ∧ τ≤ℓ^2/b ∧ b*H/ℓ^4≤m ∧ m≤C*(J+2)^2*H/ℓ^4 ∧
      (∑ i∈range u,((ψ i)⁻¹)^2)≤ℓ^6/(3*b^2*H) := by
  obtain ⟨a,_,z,zp,b,bp,C,Cp,all⟩ := uniform_retained_centers cp qp Bp largeB pos lower upper
  refine ⟨b,bp,C,Cp,?_⟩
  have ranks := deadline_uniform_observer_ranks (K₀:=B+1) (C:=1) Bp Jp (by linarith) zp zero_lt_one qp pos lower upper
  have growth := deadline_uniform_growth (2/B) (by positivity) pos lower upper
  filter_upwards [all,ranks,growth,eventually_gt_atTop (0:ℕ)] with n hgeo fit grow nz
  intro q M₁ M₂ S₂ S₃ k F qq q1 mn ct mt su th H ℓ Δ v s t γ L ψ u τ m cen
  obtain ⟨k',F',_,unique,_,_,loc,inner,_,_,_,_,_,curve⟩ := hgeo q M₁ M₂ S₂ S₃ qq q1 mn ct mt su th
  obtain ⟨rfl,rfl⟩ := unique k F cen
  have room := (fit q F qq q1 loc inner.2.le).1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp : 0<d n := zero_lt_two.trans_le grow.1
  have lp : 0<ℓ := zero_lt_two.trans_le grow.2.2.1
  have Hp : 0<H := by dsimp only [H]; positivity
  have wide₀ := mul_le_mul_of_nonneg_left grow.2.2.2.2.2.2.1 Bp.le
  have wide : 2≤H/ℓ^2 := by convert wide₀ using 1 <;> dsimp only [H,ℓ] <;> field_simp
  exact printed_clock_scales ψ Hp lp bp Cp Jp wide room (fun i hi => curve i (Nat.cast_nonneg _) hi.le)

end GTAll.Service
