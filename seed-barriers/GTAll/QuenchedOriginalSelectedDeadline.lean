import GTAll.QuenchedDeadlineAtomBound
import GTAll.OriginalPassingSelectedCenter
namespace GTAll.Service
open Finset Filter Topology Real MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Marks
open Classical
local instance (priority := 2000) selectedBoundFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 1400000
attribute [local irreducible] originalDeadlineAtomBound paperDeadlineConclusion manuscriptDeadlineMask RetainedCenter members

/-- Common constants and the threshold in n precede q, the entire observed
environment, the exact seed set, and all deterministic orderings. The selected
center is computed from the observation; passing is the sole environment gate. -/
theorem uniform_selected_deadline_on_original_graph_atom {d : ℕ → ℝ} {qmin c B J K₀ C_A a₀ C₀ C_m : ℝ}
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
    ∀ (k : ℕ) (r : Fin n → ℕ),(∀ v,0<r v) →
    ∀ (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent] (x : Address n (Fin n) → Bool),
    (graph x).induce {v | r v=1}=H →
    let e : EnvironmentPoint := ⟨n,(r,x)⟩
    let θ := selectedCenter (projectedCoefficients c (d n) q e) n (d n) B
    ∀ (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
      (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m θ.1 →
    ∀ edge : d n/n<1,originalDeadlineAtomBound r H S ord scan walk (d n) q c B J K₀ θ.1 θ.2 C c₇ c₈ edge := by
  obtain ⟨C,Cp,c₇,p₇,c₈,p₈,decay,bounds⟩ := common_deadline_with_decay (C₀:=C₀)
    qp cp Bp Jp Kp Dp small smallc cm largeB chooseJ positive lower upper
  refine ⟨C,Cp,c₇,p₇,c₈,p₈,decay,?_⟩
  filter_upwards [bounds,actual_passing_selected_center cp qp Bp largeB positive lower upper] with n all centers
  obtain ⟨p0,p1,uniform⟩ := all
  refine ⟨p0,p1,?_⟩
  intro q qq k r rv H inst x observed e θ S ord scan walk M order mask edge
  apply original_deadline_bound_of_free r H S ord scan walk (d n) q c B J K₀ θ.1 θ.2 C c₇ c₈ p0 edge
  apply uniform q qq k r rv H S ord scan walk θ.1 θ.2 _ mask edge
  exact @centers q qq C_A a₀ C₀ C_m k (r,x) r H inst rfl rfl
    (fun j => congrArg (fun G => ordinaryPower G j) observed.symm) rv S ord scan walk mask
end GTAll.Service
