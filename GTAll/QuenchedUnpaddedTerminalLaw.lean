import GTAll.ConditionalTerminalMoments
import GTAll.InducedGraphEvents
namespace GTAll.Quenched
open MeasureTheory GTAll.Marks
open Classical

/-- Integrating a statistic of the original threshold vector and labelled
graph can use exactly one Bernoulli coordinate per distinct unordered pair. -/
theorem original_threshold_graph_unpadded_integral {n : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (F : (Fin n → ℕ) → SimpleGraph (Fin n) → ℝ) :
    let P := Measure.pi (fun _ : Fin n => ν)
    let Q := Measure.pi (fun _ : Address n (Fin n) => μ)
    let Q₀ := Measure.pi (fun _ : PairIndex (Fin n) => μ)
    (∫ z,F z.1 (graph z.2) ∂P.prod Q)=∫ z,F z.1 (graphOfPairs z.2) ∂P.prod Q₀ := by
  intro P Q Q₀
  let read (x : Address n (Fin n) → Bool) (i : PairIndex (Fin n)) := x (.inl i.val)
  have law : Q.map read=Q₀ := original_edges μ
  have eq (x) : graph x=graphOfPairs (read x) := by
    ext u v
    exact ⟨fun h => ⟨h.1,h.2⟩,fun ⟨ne,on⟩ => ⟨ne,on⟩⟩
  let j := Prod.map (id : (Fin n → ℕ) → _) read
  have jm : Measurable j := measurable_id.prodMap (measurable_of_countable read)
  have joint : (P.prod Q).map j=P.prod Q₀ := by
    rw [show (P.prod Q).map j=(P.map id).prod (Q.map read) from (Measure.map_prod_map P Q measurable_id (measurable_of_countable read)).symm,Measure.map_id,law]
  let G (z : (Fin n → ℕ) × (PairIndex (Fin n) → Bool)) := F z.1 (graphOfPairs z.2)
  calc
    _ = ∫ z,G (j z) ∂P.prod Q := integral_congr_ae (.of_forall (fun z => congrArg (F z.1) (eq z.2)))
    _ = ∫ z,G z ∂(P.prod Q).map j := (integral_map jm.aemeasurable (measurable_of_countable G).aestronglyMeasurable).symm
    _ = _ := by rw [joint]

end GTAll.Quenched
