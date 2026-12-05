import GTAll.QueueOrdinaryLabels
import GTAll.DeadlineSeedBudget
import GTAll.QueueNamedPowers
import GTAll.QueueInstancePowers

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Clocks
open Classical
variable {n : ℕ}
local instance (priority := 2000) profileFinEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- Matching the ordinary induced graph to the original service record
preserves the full labelled set of each component, including its seed hits. -/
theorem graph_members_ordinary_block (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ) (scan : List (Fin n))
    (walk : H.ConnectedComponent → Fin n → List (Fin n)) (cap K : ℕ) (endTime : Option ℝ)
    (c : H.ConnectedComponent) :
    members (graphModel r H S delay scan walk cap K endTime) c=ordinaryBlock r H c := by
  ext v
  constructor
  · intro mem
    have eq := (mem_filter.mp mem).2
    change ordinaryComponent r H v=some c at eq
    by_cases hv : r v=1
    · have val : H.connectedComponentMk ⟨v,hv⟩=c := by simpa [ordinaryComponent,hv] using eq
      exact mem_map.mpr ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,val⟩,rfl⟩
    · simp [ordinaryComponent,hv] at eq
  · intro mem
    obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change ordinaryComponent r H x.val=some c
    simpa only [ordinaryComponent,dif_pos x.property,Option.some.injEq] using (mem_filter.mp hx).2

attribute [local irreducible] ordinaryPower ordinaryBlock

/-- The profile estimated after averaging over an environment-measurable seed
budget is exactly the individual service-model error h+E_U F(h)-ρ(h,k),
on the original induced graph and exact seed set, at every rank. -/
theorem physical_graph_profile (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (p : ℝ) (h : ℕ) :
    let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    (h:ℝ)+expectedMass M (initial order ∅).seen p h-
      retainedMass (1+p*ordinaryPower H 2) ((ordinaryPower H 2/n)*S.card) (p^2*ordinaryPower H 3) h=
      profileError (ordinaryBlock r H) p ((S.card:ℝ)/n) S h := by
  dsimp only
  rw [graph_seed_expected_mass]
  have block : members (graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none)=ordinaryBlock r H :=
    funext (graph_members_ordinary_block r H S _ _ _ _ _ _)
  rw [block]
  exact profile_named_identity (ordinaryBlock r H) S p n _ _ h (ordinary_power_any_enumeration r H _ 2) (ordinary_power_any_enumeration r H _ 3)

end GTAll.Service
