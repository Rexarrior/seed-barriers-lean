import GTAll.QueueOriginalIntegral

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Clocks
open Classical
variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I]
local instance originalSeedMixtureFinsetSpace : MeasurableSpace (Finset V) := ⊤
local instance originalSeedMixtureFinsetDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- Frozen-disintegration identity for the actual full graph, private cells
and a seed budget selected from the induced graph. After freezing, the same
unrevealed edges and completion cells constitute the single Bernoulli word
driving the physical exploration. -/
theorem original_graph_seed_word_integral (N : ℕ) (r : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (k : SimpleGraph (Ordinary r) → ℕ) (kn : ∀ H,k H≤Fintype.card V)
    (F : SimpleGraph (Ordinary r) → Finset V →
      ((↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ I) → Bool) → ℝ) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let P := Measure.pi (fun _ : Address N V => μ)
    let J := Measure.pi (fun _ : I => μ)
    let H := Measure.pi (fun _ : PairIndex (Ordinary r) => μ)
    let Q := Measure.pi (fun _ : ↥D ⊕ I => μ)
    let G (x : Address N V → Bool) := (graph x).induce {v | r v=1}
    (∫ z,(∫ S,F (G z.1) S (Sum.elim (fun e : ↥D => z.1 (.inl e.val)) z.2)
      ∂seeds (k (G z.1)) (kn (G z.1))) ∂P.prod J)=
      ∫ h,(∫ z,F (graphOfPairs h) z.1 z.2 ∂(seeds (k (graphOfPairs h)) (kn _)).prod Q) ∂H := by
  let D := randomEdges (univ.filter (fun v => 2≤r v))
  let J := Measure.pi (fun _ : I => μ)
  let B := Measure.pi (fun _ : ↥D => μ)
  let Q := Measure.pi (fun _ : ↥D ⊕ I => μ)
  let σ (G : SimpleGraph (Ordinary r)) := seeds (k G) (kn G)
  let eval₀ G (b : ↥D → Bool) (j : I → Bool) := ∫ S,F G S (Sum.elim b j) ∂σ G
  have eq := original_graph_integral_by_environment N r μ J eval₀
  apply eq.trans
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro h
  let G := graphOfPairs h
  let join := MeasurableEquiv.sumPiEquivProdPi (fun _ : ↥D ⊕ I => Bool)
  let obs (S : Finset V) (z : (↥D → Bool) × (I → Bool)) := F G S (Sum.elim z.1 z.2)
  have law : Q.map join=B.prod J := (measurePreserving_sumPiEquivProdPi (fun _ : ↥D ⊕ I => μ)).map_eq
  have swap : (∫ z,(∫ S,obs S z ∂σ G) ∂B.prod J)=∫ S,(∫ z,obs S z ∂B.prod J) ∂σ G :=
    integral_integral_swap Integrable.of_finite
  change (∫ b,∫ j,∫ S,obs S (b,j) ∂σ G ∂J ∂B)=∫ z : Finset V × ((↥D ⊕ I) → Bool), F G z.1 z.2 ∂(σ G).prod Q
  rw [←integral_prod (fun z => ∫ S,obs S z ∂σ G) Integrable.of_finite,swap,integral_prod _ Integrable.of_finite]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro S
  change (∫ z,obs S z ∂B.prod J)=∫ x,F G S x ∂Q
  rw [←law,integral_map join.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply congrArg (F G S)
  funext i
  cases i <;> rfl

end GTAll.Service
