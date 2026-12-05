import GTAll.TypedJets
import GTAll.ClockQueueMargins
import GTAll.PhysicalTile

namespace GTAll.ClockMargins
open Finset Real MeasureTheory GTAll.Prescribed GTAll.Clocks GTAll.ERCenter

/-- Eq:pw-drift at every actual physical time for the prescribed iid model.
Both versions of total degree follow from the stub indexing and exact list
mean, with the same threshold law in the physical mean and in F. -/
theorem prescribed_original_clock_drift {n k : ℕ} (np : 0<n) (j : Fin n → ℕ)
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) {d : ℝ} (dp : 0<d)
    (avg : mean (fun i => (j i:ℝ))=d) (ν : Measure ℕ) [IsProbabilityMeasure ν] (a : ℕ) {u : ℝ} (un : 0≤u) :
    let z := hitProb u
    let F := response j d (thresholdCDF ν)
    (endCount k:ℝ)=n*d ∧ testDrift (k:=k) j (fun _ => ν) a u=n*d*(1-z)*GTAll.drift F (a/n) z := by
  intro z F
  letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have total : (∑ i,(j i:ℝ))=n*d := by
    simp only [mean,Fintype.card_fin] at avg
    field_simp at avg; linarith only [avg]
  have ends : endCount k=∑ i,j i := by
    simpa only [Fintype.card_fin,Fintype.card_sigma] using Fintype.card_congr idx
  have em : (endCount k:ℝ)=∑ i,(j i:ℝ) := by exact_mod_cast ends
  have eq := centered_drift j (fun _ => ν) a un ((mul_pos nr dp).trans_eq total.symm)
  have r : vertexResponse j (fun _ => thresholdCDF ν) z=F z :=
    (GTAll.TypedMargin.typed_physical_response j avg (fun _ => thresholdCDF ν) z).symm
  refine ⟨em.trans total,?_⟩
  change (endCount k:ℝ)*Real.exp (-2*u)-meanProfile j (fun _ => ν) a u=_
  change (∑ i,(j i:ℝ))*Real.exp (-2*u)-meanProfile j (fun _ => ν) a u=
    (∑ i,(j i:ℝ))*(1-z)*(a/(Fintype.card (Fin n):ℝ)+(1-a/(Fintype.card (Fin n):ℝ))*vertexResponse j (fun _ => thresholdCDF ν) z-z) at eq
  rw [em,eq,total,r,Fintype.card_fin]
  rfl

end GTAll.ClockMargins
