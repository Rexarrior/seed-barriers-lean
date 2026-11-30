import GTAll.ERMarkedVariance
import Mathlib.MeasureTheory.Integral.Pi

namespace GTAll.ERCenter
open Finset MeasureTheory GTAll.Marks GTAll.Rows
open Classical

/-- The exact complex probability generating function of a finite binomial
law on the manuscript's common Bernoulli row measure. -/
theorem binomial_complex_transform (I : Type*) [Fintype I] (b : Measure Bool) [IsProbabilityMeasure b] (z : ℂ) :
    (∫ k : ℕ,z^k ∂binomLaw I b)=(1-(b.real {true}:ℂ)+(b.real {true}:ℂ)*z)^Fintype.card I := by
  let g (x : Bool) := if x=true then z else 1
  have ident (x : I → Bool) : z^(univ.filter (fun i => x i=true)).card=∏ i,g (x i) := by
    simp [g,prod_ite,Finset.filter_not]
  have row : (∫ x,g x ∂b)=1-(b.real {true}:ℂ)+(b.real {true}:ℂ)*z := by
    have split : g=(fun _ : Bool => (1:ℂ))+({true}:Set Bool).indicator (fun _ => z-1) := by
      funext x
      cases x <;> simp [g,Set.indicator_apply]
    rw [split]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator MeasurableSet.of_discrete),
      integral_const,measureReal_univ_eq_one,one_smul,integral_indicator MeasurableSet.of_discrete,setIntegral_const,
      Complex.real_smul]
    ring
  let k (x : I → Bool) := (univ.filter (fun i => x i=true)).card
  change (∫ j,z^j ∂(Measure.pi (fun _ : I => b)).map k)=_
  rw [integral_map (measurable_of_countable k).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  change (∫ x,z^(univ.filter (fun i => x i=true)).card ∂Measure.pi (fun _ : I => b))=_
  simp_rw [ident]
  letI ms : MeasureSpace Bool := ⟨b⟩
  haveI : IsProbabilityMeasure (volume : Measure Bool) := inferInstanceAs (IsProbabilityMeasure b)
  have fub := integral_fintype_prod_eq_pow I g
  change (∫ x,∏ i,g (x i) ∂Measure.pi (fun _ : I => b))=(∫ x,g x ∂b)^Fintype.card I at fub
  rw [fub,row]

/-- Exact transform at any single integer service rank of the actual annealed
graph marking process, before the central-limit step. The number of trials
and threshold crossing probability both come from the physical graph. -/
theorem original_marked_count_transform {V : Type*} [Fintype V] [DecidableEq V] (n t : ℕ)
    (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (z : ℂ) :
    let m := Fintype.card {v : V // v∉S}
    let Q := bin (μ.real {true}) t (thresholdCDF ν)
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
    (∫ w,z^(X w) ∂P)=(1-(Q:ℂ)+(Q:ℂ)*z)^m := by
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
  let b := hitLaw t t ν μ
  have law : P.map X=binomLaw {v : V // v∉S} b := full_count_law S ν μ t
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have xm : Measurable X := by
    let f := fun w : (V → ℕ) × Innovations n V => (w.1,prefixTape t (fullTape S w.1 w.2))
    have mf : Measurable f := measurable_fst.prodMk ((prefix_measurable t).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun w => nonseedCount S w.1 w.2 t)).comp mf
  dsimp only
  change (∫ w,z^(X w) ∂P)=_
  rw [←integral_map xm.aemeasurable (measurable_of_countable (fun j : ℕ => z^j)).aestronglyMeasurable,law,
    binomial_complex_transform,threshold_crossing_real]

end GTAll.ERCenter
