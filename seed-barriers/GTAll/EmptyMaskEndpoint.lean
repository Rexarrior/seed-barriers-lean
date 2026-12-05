import GTAll.OriginalPhaseEnergy

namespace GTAll.Service
open Finset MeasureTheory ProbabilityTheory GTAll.Energy GTAll.Revealment
open Classical

local instance (priority := 2000) endpointVertexEq : DecidableEq (Fin 5) :=
  (inferInstance : LinearOrder (Fin 5)).toDecidableEq

def endpointThreshold (v : Fin 5) := if v=0 then 1 else 2

noncomputable def endpointRoot (H : SimpleGraph {v : Fin 5 // endpointThreshold v=1}) :=
  H.connectedComponentMk ⟨0,by simp [endpointThreshold]⟩

theorem endpoint_component_unique (H : SimpleGraph {v : Fin 5 // endpointThreshold v=1})
    (c : H.ConnectedComponent) : c=endpointRoot H := by
  refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
  apply congrArg H.connectedComponentMk
  apply Subtype.ext
  by_contra off
  have hv := v.property
  simp [endpointThreshold,off] at hv

/-- The coefficients are those of the actual induced one-vertex graph,
    with four distinct threshold-two outside vertices. They are
    independent of the frozen seed and schedule. -/
theorem empty_mask_coefficients (H : SimpleGraph {v : Fin 5 // endpointThreshold v=1})
    [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent]
    (S : Finset (Fin 5)) (scan : List (Fin 5)) (walk : H.ConnectedComponent → Fin 5 → List (Fin 5)) :
    let M := graphModel endpointThreshold H S (fun _ => 1) scan walk 2 2 (some 0)
    let p : ℝ := 1/2
    let U := u₀ M p
    let G := gain M p
    let eps := 1-(1+U)*G
    let Λ := G*(2+U*2)/eps
    U=1/2 ∧ G=1 ∧ eps= -(1/2) ∧ Λ= -6 ∧
      (∑ c : H.ConnectedComponent,((members M c).card:ℝ)^3)=1 ∧
      (∀ c,(survivalFactor p (members M c).card (2*2))⁻¹=16) := by
  let M := graphModel endpointThreshold H S (fun _ => 1) scan walk 2 2 (some 0)
  let a := endpointRoot H
  have allc : (univ : Finset H.ConnectedComponent)={a} := by
    ext c; simp [a,endpoint_component_unique H c]
  have mems (c : H.ConnectedComponent) : members M c={0} := by
    ext v
    by_cases eq : v=0
    · subst v
      rw [endpoint_component_unique H c]
      simp [members,M,graphModel,ordinaryComponent,endpointRoot,endpointThreshold]
      exact SimpleGraph.Reachable.refl _
    · simp [members,M,graphModel,ordinaryComponent,endpointThreshold,eq]
  have U : u₀ M (1/2)=1/2 := by simp [u₀,allc,mems]
  have others : M.slow= (univ : Finset (Fin 5)).erase 0 := by
    ext v; by_cases yes : v=0 <;> simp [M,graphModel,endpointThreshold,yes]
  have G : gain M (1/2)=1 := by
    unfold gain
    rw [others]
    calc
      _ = ∑ _u∈(univ : Finset (Fin 5)).erase 0,(1/4:ℝ) := by
        apply sum_congr rfl
        intro u hu
        have ne := (mem_erase.mp hu).1
        norm_num [M,graphModel,endpointThreshold,ne]
      _ = _ := by norm_num [card_erase_of_mem,nsmul_eq_mul]
  have S₃ : (∑ c : H.ConnectedComponent,((members M c).card:ℝ)^3)=1 := by simp [allc,mems]
  have A (c : H.ConnectedComponent) : (survivalFactor (1/2) (members M c).card (2*2))⁻¹=16 := by
    norm_num [survivalFactor,mems]
  refine ⟨U,G,?_,?_,S₃,A⟩
  · change 1-(1+u₀ M (1/2))*gain M (1/2)=_
    rw [U,G]; norm_num
  · change gain M (1/2)*(2+u₀ M (1/2)*2)/(1-(1+u₀ M (1/2))*gain M (1/2))=_
    rw [U,G]; norm_num

/-- Averaging over the exact uniform seed law gives unit phase for an
    empty mask for every numerical realization of the original phase.
    Centering at any fixed delay then gives another constant function. -/
theorem empty_exact_phase {n a : ℕ} (ha : a≤n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (field : ExactSeeds n a → Bits ι → ℂ) :
    letI : MeasurableSpace (ExactSeeds n a) := ⊤
    let Z (b : Bits ι) := ∫ s,if (fun _ : ExactSeeds n a => false) s then field s b else (1:ℂ) ∂fixedSeedLaw ha
    (∀ b,Z b=1) ∧ dirichlet p Z=0 ∧ dirichlet p (fun b => Z b-meanC p Z)=0 := by
  letI : MeasurableSpace (ExactSeeds n a) := ⊤
  haveI : IsProbabilityMeasure (fixedSeedLaw ha) := by unfold fixedSeedLaw; infer_instance
  simp [constant_phase_zero]

/-- Any positive numerical constant gives a strictly negative RHS if
    the displayed estimate is applied even to an identically empty mask.
    The left side is the energy of its actual constant phase. -/
theorem empty_mask_counterexample (H : SimpleGraph {v : Fin 5 // endpointThreshold v=1})
    [DecidableRel H.Adj] [DecidableEq H.ConnectedComponent] (C : ℝ) (positive : 0<C) :
    let M := graphModel endpointThreshold H ∅ (fun _ => 1) (labelOrder (Equiv.refl _)) (graphWalk endpointThreshold H (fun _ _ => Equiv.refl _)) 2 2 (some 0)
    let p : ℝ := 1/2
    let Λ := gain M p*(2+u₀ M p*2)/(1-(1+u₀ M p)*gain M p)
    let S₃ := ∑ c : H.ConnectedComponent,((members M c).card:ℝ)^3
    let I := randomEdges M.slow
    let energy := dirichlet (fun _ : {e // e∈I} => p) (fun _ => (1:ℂ))
    energy=0 ∧ ¬ energy≤C*16^2*p*S₃*(Λ+2)+C*5^2*0 := by
  obtain ⟨_,_,_,val,S₃,_⟩ := empty_mask_coefficients H ∅ (labelOrder (Equiv.refl _)) (graphWalk endpointThreshold H (fun _ _ => Equiv.refl _))
  dsimp only at val S₃ ⊢
  rw [constant_phase_zero,val,S₃]
  constructor
  · rfl
  · nlinarith

end GTAll.Service
