import GTAll.ReferencePhysicalCenterScales
namespace GTAll.ERCenter
open MeasureTheory GTAll.Quenched GTAll.Marks
/-- Observing the threshold list and the entire induced threshold-one graph. -/
abbrev PrefixObservation (n : ℕ) := (r : Fin n → ℕ) × SimpleGraph (Ordinary r)
instance prefixObsMeas (n : ℕ) : MeasurableSpace (PrefixObservation n) := ⊤
instance prefixObsDisc (n : ℕ) : DiscreteMeasurableSpace (PrefixObservation n) := ⟨fun _ => trivial⟩

noncomputable def prefixObservation {n : ℕ} (z : ReferenceInput n) : PrefixObservation n :=
  ⟨z.1,(graph z.2).induce {v | z.1 v=1}⟩

noncomputable def prefixObservedCenter {n : ℕ} (c d q B : ℝ) (o : PrefixObservation n) : ℝ := by
  classical
  let N := (n:ℝ)
  let clip (lo hi x : ℝ) := max lo (min hi x)
  let v : ReferenceCoefficients := ⟨(Finset.univ.filter (fun i => o.1 i=1)).card,
    (Finset.univ.filter (fun i => o.1 i=2)).card,ordinaryPower o.2 2,ordinaryPower o.2 3⟩
  let projected : ReferenceCoefficients :=
    ⟨clip ((1-(c+c/8)/d)/(d/N)) ((1-(c-c/8)/d)/(d/N)) v.firstCount,
   clip (N*q/2) (3*N*q/2) v.secondCount,
   clip (N/(2*c)) (2*N/c) v.susceptibility,
   clip (N*d^2/(2*c^3)) (2*N*d^2/c^3) v.third⟩
  exact (selectedCenter projected N d B).1

theorem prefix_observed_center_exact {n : ℕ} (c d q B : ℝ) (z : ReferenceInput n) :
    prefixObservedCenter c d q B (prefixObservation z)=(selectedCenter (projectedCoefficients c d q ⟨n,z⟩) n d B).1 := rfl

end GTAll.ERCenter
