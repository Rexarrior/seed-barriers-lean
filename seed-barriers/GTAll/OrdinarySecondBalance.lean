import GTAll.OrdinaryFreshInnovation
import GTAll.RootCollisionBalance
import GTAll.OrdinaryLargestComponent

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- On the original graph, subtracting the predictable collision opportunity
leaves the innovation formed only from as-yet undiscovered targets. -/
theorem fresh_root_balance (u : V) (room : Fintype.card V≤n) (b : Address n V → Bool) (p : ℝ) :
    let x := latent {u} (fun _ => 1) b
    let T : ℝ := ordinaryRootSize (graph b) u
    let A := ∑ a : Cell n V,rootOpportunity u x a
    let Z := ∑ a : Cell n V,freshInnovation u p a x
    (1-Fintype.card V*p)*T+p*A=1+Z ∧
      (∑ a : Cell n V,freshTargetGate u a x)=Fintype.card V*T-A ∧ 0≤A ∧ A≤T^2 := by
  let x := latent {u} (fun _ => 1) b
  have t : (closure (graph b) (fun _ => 1) {u}).card=ordinaryRootSize (graph b) u := by
    rw [threshold_one_component]; unfold ordinaryRootSize
    apply congrArg Finset.card; ext v; simp only [mem_filter,mem_univ,true_and]
  have old := physical_root_collision_identity u room b p
  have budget := physical_root_budget u room b
  dsimp only at old budget ⊢
  rw [t] at old budget
  have calcGate (a : Cell n V) : freshTargetGate u a x=rootGate u a x-rootOpportunity u x a := by
    by_cases l : rootLive u x a.1.val <;> by_cases k : a.2∈rootActive u x a.1.val <;>
      simp [freshTargetGate,rootGate,rootOpportunity,l,k]
  have calcMark (a : Cell n V) : freshInnovation u p a x=rootInnovation u p a x-rootCollision u x a+p*rootOpportunity u x a := by
    by_cases l : rootLive u x a.1.val <;> by_cases k : a.2∈rootActive u x a.1.val <;> cases bit : x a <;>
      simp [freshInnovation,rootInnovation,centeredMark,freshTargetGate,rootGate,rootCollision,rootOpportunity,l,k,bit]
  change _+p*(∑ a,rootOpportunity u x a)=1+∑ a,freshInnovation u p a x ∧
    (∑ a,freshTargetGate u a x)=_-(∑ a,rootOpportunity u x a) ∧ _ ∧ _
  simp_rw [calcMark,calcGate,sum_add_distrib,sum_sub_distrib,←mul_sum]
  exact ⟨by linarith only [old],by rw [budget.1],sum_nonneg (fun a _ => by unfold rootOpportunity; positivity),budget.2⟩

end GTAll.Quenched
