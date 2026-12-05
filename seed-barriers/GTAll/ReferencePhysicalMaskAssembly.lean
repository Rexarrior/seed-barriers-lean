import GTAll.QueueGraphPowerIdentities
import GTAll.QueuePrintedEnvironment
import GTAll.DeadlineManuscriptMask

namespace GTAll.Service
open Finset Real GTAll.Quenched GTAll.Clocks GTAll.Path
open Classical
local instance (priority := 2000) maskAssemblyFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] members ordinaryPower ordinaryBlock
set_option maxHeartbeats 1000000

/-- The actual six mask tests plus the observed service gate accept the
sample for the same graph, component traversal, and actual seed set.
The final test is the finite integer running supremum from the averaged
profile lemma; no extension to times larger than H₀ occurs. -/
theorem actual_mask_from_observed_tests {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [decC : DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d c q B C_A a₀ C C_m kH : ℝ) :
    let p := d/n
    let ℓ := log n
    let h₀ := B*n/d^4
    let A₀ := h₀/ℓ^5
    let L := univ.filter (fun v => 2≤r v)
    let M₁ := ((univ.filter (fun v => r v=1)).card:ℝ)
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    H∈earlyEnvironmentGate r c d q C_A →
    |M₁-n*((1-c/d)/d)|≤a₀*n/(C*d^2*ℓ^2) → |ordinaryPower H 2/n-1/c|≤a₀/ℓ^2 →
    |M₂/(n*q)-1|≤a₀/ℓ^2 → |(S.card:ℝ)-kH|≤A₀/C_m →
    |((L∩S).card:ℝ)-(S.card:ℝ)*L.card/n|≤A₀/C_m →
    running (profileError (ordinaryBlock r H) p ((S.card:ℝ)/n) S) ⌊h₀⌋₊≤d*A₀/C_m →
    manuscriptDeadlineMask M order c d q B C_A a₀ C C_m kH := by
  cases Subsingleton.elim decC (Classical.decEq H.ConnectedComponent)
  intro p ℓ h₀ A₀ L M₁ M₂ M order gate l₁ sus l₂ center outside profile
  have pow (j : ℕ) : (∑ a : H.ConnectedComponent,((members M a).card:ℝ)^j)=ordinaryPower H j :=
    original_service_component_power r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) j
  have first : (Fintype.card (Ordinary r):ℝ)=M₁ :=
    congrArg (fun k : ℕ => (k:ℝ)) (Fintype.card_subtype (fun i => r i=1))
  obtain ⟨slack,s₂,s₃,two,cut⟩ := gate
  rw [first] at slack
  unfold manuscriptDeadlineMask
  simp only [Fintype.card_fin,pow 2,pow 3]
  refine ⟨slack,s₂,s₃,two,?_,l₁,sus,l₂,center,outside,?_⟩
  · intro i
    rw [graph_members_ordinary_block]
    exact cut i
  · intro h hr
    rw [show M.seed=S from rfl,physical_graph_profile r H S ord scan walk p h]
    exact (le_running _ (Nat.le_floor hr)).trans profile
end GTAll.Service
