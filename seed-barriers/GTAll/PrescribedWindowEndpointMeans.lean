import GTAll.PrescribedWindowConditionedCount

namespace GTAll.ClockMargins
open Filter Finset MeasureTheory Set Real GTAll.Clocks GTAll.ClockQueue GTAll.GraphPorts GTAll.Endpoints

/-- At the physical endpoint, each binomial row has the common success
probability β. Both bounds use the normalized mean deficiencies of eq:pw-count. -/
theorem endpoint_count_at_beta (C β : ℝ) (non : 0≤β) (below : β<1) :
    ∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
      ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
      (endCount k:ℝ)=n*d → d^2≤n → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → (∀ i,0<j i) →
      ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
        [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
        [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
        (ν : Measure ℕ),[IsProbabilityMeasure ν] → ∀ (a : ℕ) (ha : a≤Fintype.card (Fin n)),0<a →
        ∀ (ε : ℝ),0<ε →
      let u := -log (1-β)
      let Q := lifetime.map (expired u)
      let Bn i := GTAll.Marks.binomLaw (Fin (j i)) Q
      let P := inputLaw j (fun _ => ν) a ha
      let own := fun e => (idx e).1
      let fits (z : ClockInput j) (g : DegreeGraphs own) :=
        pairMate (allPairs own z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates own g.val
      let η := (∑ i,((Bn i).prod ν).real {x | x.1<x.2})/n
      let δ := (∑ i,(Bn i).real {k | k<2})/n
      let S := {z | ∃ g,fits z g}
      let B := {z | u<stopped idx z ∧ ∃ g,fits z g ∧
        (n*η+n*ε<(n:ℝ)-(graphTerminal g.val z.1.2 z.1.1).card ∨
          ((graphTerminal g.val z.1.2 z.1.1).card:ℝ)<n*ν.real {2}*(1-δ)-n*ε)}
      Q.real {true}=β ∧ P.real S=mass own k ∧ P.real B/P.real S≤2*exp (96*d^2-2*n*ε^2) := by
  filter_upwards [conditioned_endpoint_count C] with d physical
  intro n k _ _ j idx total large env jp _ _ _ _ _ _ ν _ a ha ap ε ep u Q Bn P own fits η δ S B
  have pn : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt)
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  haveI (i : Fin n) : IsProbabilityMeasure (Bn i) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have ids := iid_two_mean Bn (ν.real {2})
  simp only [Fintype.card_fin] at ids
  have miss : (n:ℝ)*η=∑ i,((Bn i).prod ν).real {x | x.1<x.2} := by dsimp [η]; field_simp
  have two : (n:ℝ)*ν.real {2}*(1-δ)=∑ i,ν.real {2}*(Bn i).real (Ici 2) := by
    have eq := (eq_div_iff pn.ne').mp ids.symm
    dsimp only [δ]; linarith only [eq]
  refine ⟨(clock_beta_parameter non below).2,?_⟩
  dsimp only [B]
  rw [miss,two]
  exact physical n k j idx total large env jp ν a ha ap u ε ep

end GTAll.ClockMargins
