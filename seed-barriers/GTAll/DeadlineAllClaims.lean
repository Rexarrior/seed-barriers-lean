import GTAll.DeadlinePaperTheorem
import GTAll.DeadlineAdmissibleConstants
import GTAll.DeadlineOriginalGraphAtom
import GTAll.DeadlineDecay

namespace GTAll.Service
open Finset Filter Topology Real MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
local instance (priority := 2000) jointDeadlineFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Complete manuscript deadline conclusion, including the faster-than-any-
power decay of the exact same uniform error used for physical success. -/
theorem common_deadline_with_decay {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
    (qp : 0<qmin) (cp : 0<c) (Bp : 0<B) (Jp : 3≤J) (Kp : B<K₀) (Dp : 0<C_A)
    (small : a₀≤1/64) (smallc : c*a₀≤1/64) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (chooseJ : 8*c≤qmin*(1/(2*c)/2)*(J-1)*B)
    (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
  ∃ C>0,∃ c₇>0,∃ c₈>0,
    (∀ j : ℕ,Tendsto (fun n : ℕ => (n:ℝ)^j*(C*(n+1)*exp (-c₇*n/((d n)^5*(log n)^10))+
      C*exp (-c₈*n/((d n)^4*(log n)^2)))) atTop (𝓝 0)) ∧ ∀ᶠ n : ℕ in Filter.atTop,
    0<d n/n ∧ d n/n<1 ∧ ∀ (q : ℝ), q∈Set.Icc qmin 1 →
    ∀ (k : ℕ) (r : Fin n → ℕ), (∀ v,0<r v) →
    ∀ (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (kH F : ℝ),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*(d n/n)^2) (1+(d n/n)*S₂) (S₂/n) ((d n/n)^2*S₃)
      (B*n/(d n)^4) kH F →
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m kH →
    ∀ edge : d n/n<1,paperDeadlineConclusion r H S ord scan walk (d n) q c B J K₀ kH F C c₇ c₈ edge := by
  obtain ⟨C,Cp,c₇,p₇,c₈,p₈,all⟩ := manuscript_deadline_uniform (C₀:=C₀)
    qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ positive lower upper
  exact ⟨C,Cp,c₇,p₇,c₈,p₈,deadline_error_decay C c₇ c₈ p₇ p₈ positive upper,all⟩

end GTAll.Service
