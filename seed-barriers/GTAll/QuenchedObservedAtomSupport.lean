import GTAll.QuenchedPrefixObservation
import GTAll.AnnealedPermutationBudgets
namespace GTAll.ERCenter
open Finset Set MeasureTheory GTAll.Quenched GTAll.Marks
open scoped Classical

/-- The actual observation has a positive atom almost surely, even though
the independent iid thresholds have countably infinite support. -/
theorem original_prefix_observation_supported {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (positive : ν.real {0}=0) :
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let env := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let P := U.prod env
    let obs (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
    ∀ᵐ x ∂env,(∀ i,0<x.1 i) ∧ (P.map obs) {prefixObservation x}≠0 := by
  intro U env P obs
  have zero : ν {0}=0 := (ENNReal.toReal_eq_zero_iff _).mp positive |>.resolve_right (measure_ne_top _ _)
  have supp : ∀ᵐ v ∂ν,0<v := ae_iff_of_countable.mpr fun v hv => Nat.pos_of_ne_zero (fun h => hv (h ▸ zero))
  have all : ∀ᵐ r ∂Measure.pi (fun _ : Fin n => ν),∀ i,0<r i :=
    ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => ν) (i:=i)).eventually supp
  have labels : ∀ᵐ x ∂env,∀ i,0<x.1 i := (Measure.quasiMeasurePreserving_fst
    (μ:=Measure.pi (fun _ : Fin n => ν)) (ν:=Measure.pi (fun _ : Address n (Fin n) => μ))).ae all
  let o := @prefixObservation n
  have om : Measurable o := measurable_of_countable _
  have marginal : P.map obs=env.map o := by
    change (U.prod env).map (o ∘ Prod.snd)=_
    rw [←Measure.map_map om measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  have supported : ∀ᵐ z ∂env.map o,(env.map o) {z}≠0 := ae_iff_of_countable.mpr fun _ h => h
  rw [marginal]
  exact labels.and (ae_of_ae_map om.aemeasurable supported)
end GTAll.ERCenter
