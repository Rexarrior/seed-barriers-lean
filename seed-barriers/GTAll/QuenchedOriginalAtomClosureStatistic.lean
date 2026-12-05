import GTAll.QuenchedReconstructedGraph
import GTAll.QuenchedPhysicalPrefixAtom
import GTAll.ConditionalTerminalMoments
namespace GTAll.ERCenter
open Finset Set MeasureTheory GTAll.Marks GTAll.Quenched GTAll.Service
open scoped Classical
set_option maxHeartbeats 1100000

/-- Joint mass of any terminal-size event at a fixed observed threshold list and ordinary graph, including atoms of zero probability. -/
theorem original_closure_size_observation_mass {n : ℕ}
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (σ : Measure (Finset (Fin n))) [IsProbabilityMeasure σ] (J : Set ℕ)
    (r : Fin n → ℕ) (positive : ∀ v,0<r v) (H : SimpleGraph (Ordinary r)) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let O := {z : ReferenceInput n | prefixObservation z=⟨r,H⟩}
    let D := randomEdges (Finset.univ.filter (fun v => 2≤r v))
    let Q := Measure.pi (fun _ : ↥D => μ)
    (σ.prod P).real {z | z.2∈O ∧ (closure (graph z.2.2) z.2.1 z.1).card∈J} =
      P.real O*(σ.prod Q).real {z | (closure (graphFromObservation r H z.2) r z.1).card∈J} := by
  intro P O D Q
  let T := Measure.pi (fun _ : Fin n => ν)
  let X := Measure.pi (fun _ : Address n (Fin n) => μ)
  let G (x : Address n (Fin n) → Bool) := (graph x).induce {v | r v=1}
  let seen := {x : Address n (Fin n) → Bool | G x=H}
  let U (S : Finset (Fin n)) := {y : ↥D → Bool | (closure (graphFromObservation r H y) r S).card∈J}
  let F (S : Finset (Fin n)) := {z : ReferenceInput n | z∈O ∧ (closure (graph z.2) z.1 S).card∈J}
  have observation (s : Fin n → ℕ) (x : Address n (Fin n) → Bool) :
      (s,x)∈O ↔ s=r ∧ x∈seen := by
    constructor
    · intro h
      have eq := congrArg Sigma.fst h
      change s=r at eq
      subst s
      exact ⟨rfl,eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    · rintro ⟨hs,h⟩
      subst s
      exact congrArg (Sigma.mk r) h
  have obs : O={r} ×ˢ seen := by ext z; exact observation z.1 z.2
  have sameDec (x : Address n (Fin n) → Bool) : (fun a b => Classical.propDecidable ((graph x).Adj a b))=instDecidableRelAdjGraph x := Subsingleton.elim _ _
  letI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (referenceEnvironmentLaw (fun _ => ν) (fun _ => μ) n)
    letI : ∀ _ : ℕ,IsProbabilityMeasure ν := fun _ => inferInstance
    letI : ∀ _ : ℕ,IsProbabilityMeasure μ := fun _ => inferInstance
    infer_instance
  letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have slice (S : Finset (Fin n)) : P.real (F S)=P.real O*Q.real (U S) := by
    let E := {x : Address n (Fin n) → Bool | G x=H ∧ (fun e : ↥D => x (.inl e.val))∈U S}
    have event : F S={r} ×ˢ E := by
      ext z
      rcases z with ⟨s,x⟩
      change ((s,x)∈O ∧ (closure (graph x) s S).card∈J) ↔ (s=r ∧ G x=H ∧ _)
      rw [observation]
      constructor
      · rintro ⟨⟨hs,h⟩,hit⟩
        subst s
        refine ⟨rfl,h,?_⟩
        change (closure (graphFromObservation r H _) r S).card∈J
        rw [←h,graphFromObservation_original r positive x,sameDec x]
        exact hit
      · rintro ⟨hs,h,hit⟩
        subst s
        refine ⟨⟨rfl,h⟩,?_⟩
        change (closure (graphFromObservation r H _) r S).card∈J at hit
        rw [←h,graphFromObservation_original r positive x,sameDec x] at hit
        exact hit
    have fac : X.real E=X.real seen*Q.real (U S) :=
      frozen_graph_event_times_free_event n r μ (fun K => K=H) (U S)
    rw [event,obs]
    change (T.prod X).real ({r} ×ˢ E)=(T.prod X).real ({r} ×ˢ seen)*_
    rw [measureReal_prod_prod,measureReal_prod_prod,fac,mul_assoc]
  rw [independent_section_probability,independent_section_probability σ Q]
  change (∫ S,P.real (F S) ∂σ)=P.real O*∫ S,Q.real (U S) ∂σ
  simp_rw [slice]
  exact integral_const_mul _ _
end GTAll.ERCenter
