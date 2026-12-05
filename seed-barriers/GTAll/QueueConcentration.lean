import GTAll.CountableMixture
import GTAll.PhysicalMaximum
import GTAll.InactiveConcentration
import GTAll.ClockReindex

namespace GTAll.Clocks

open MeasureTheory Set Finset GTAll.ClockQueue GTAll.Pairing

private theorem preimage_real_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} [IsProbabilityMeasure Q] {f : A → B}
    (law : MeasurePreserving f P Q) (E : Set B) :
    P.real (f ⁻¹' E)≤Q.real E := ENNReal.toReal_mono (measure_ne_top Q E)
      ((Measure.le_map_apply law.aemeasurable E).trans_eq (congrArg (fun μ : Measure B => μ E) law.map_eq))

/-- The named stopped-queue inequality before conditioning on simplicity.
    The probability space consists of the original independent sampled seeds,
    heterogeneous thresholds and every original clock. The variable D is any
    common degree bound, in particular the maximum degree in the paper. -/
theorem queue_concentration {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [MeasurableSpace (Finset I)] [DiscreteMeasurableSpace (Finset I)]
    (d : I → ℕ) (ν : I → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (k : ℕ) [Nonempty (Fin (endCount k))] (idx : Fin (endCount k) ≃ (Σ i,Fin (d i)))
    {l r D e : ℝ} (hl : 0≤l) (hr : l≤r) (hD : 0<D) (he : 1≤e)
    (degree : ∀ i,(d i:ℝ)≤D) (positive : ∀ i,∀ᵐ j ∂ν i,0<j) {a : ℕ} (ap : 0<a) (ha : a≤Fintype.card I) :
    let M := (endCount k:ℝ)
    let L := (Fintype.card I:ℝ)*D^2
    let N := ⌈4*(r-l)*L/e⌉₊+1
    let P := ((seeds a ha).prod (Measure.pi ν)).prod (Measure.pi (fun i => Measure.pi (fun _ : Fin (d i) => lifetime)))
    P.real {z |
      let S := z.1.1
      let R := z.1.2
      let w := originalTime idx z.2
      let p := activePrefix (fun v => (idx v).1) R S k ∅ (priorityList (Tuple.sort w))
      ∃ u∈Icc l r,u≤finish w 0 p ∧
        4*e+1< |((M-1-2*(ringsBy w p u:ℝ))-(∑ i,nonseedRow d S u i (z.2 i,R i)))-
          (M*Real.exp (-2*u)-meanProfile d ν a u)|} ≤
      2*Real.exp (-(e^2)/(2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3)))+
      2*N*(Real.exp (-(e^2)/(2*(varianceBudget d ν D (hitProb r)+D*e/3)))+
        (if a=Fintype.card I then 0 else Real.exp (-(e^2)/(2*a*D^2)))) := by
  let M := (endCount k:ℝ)
  let S := seeds a ha
  let R := Measure.pi ν
  let C := Measure.pi (fun i => Measure.pi (fun _ : Fin (d i) => lifetime))
  let J := Measure.pi (fun i => clockRowLaw (d i) (ν i))
  let P := (S.prod R).prod C
  let owner := fun v : Fin (endCount k) => (idx v).1
  let H := {z : Finset I × (∀ i,(Fin (d i) → ℝ) × ℕ) |
    ∃ u∈Icc l r,2*e+e/4< |(∑ i,nonseedRow d z.1 u i (z.2 i))-meanProfile d ν a u|}
  let row := fun z : (Finset I × (I → ℕ)) × (∀ i,Fin (d i) → ℝ) => (z.1.1,fun i => (z.2 i,z.1.2 i))
  have swap : MeasurePreserving Prod.swap (R.prod C) (C.prod R) := Measure.measurePreserving_swap
  have rowlaw : MeasurePreserving row P (S.prod J) :=
    ((MeasurePreserving.id S).prod ((clock_threshold_rows d ν).comp swap)).comp (measurePreserving_prodAssoc S R C)
  let bounds := fun (v : Finset I × (I → ℕ)) => {w : Fin (endCount k) → ℝ |
    let p := activePrefix owner v.2 v.1 k ∅ (priorityList (Tuple.sort w))
    ∃ u∈Icc 0 r,u≤finish w 0 p ∧ e+1< |(M-1-2*(ringsBy w p u:ℝ))-M*Real.exp (-2*u)|}
  let fail := fun v => originalTime idx ⁻¹' bounds v
  let W := {z : (Finset I × (I → ℕ)) × (∀ i,Fin (d i) → ℝ) | z.2∈fail z.1}
  have ep : 0<e := lt_of_lt_of_le zero_lt_one he
  have mb := countable_mixture_bound (S.prod R) C fail (fun v =>
    (preimage_real_bound (original_law d idx) (bounds v)).trans (physical_maximum k owner v.2 v.1 (hl.trans hr) ep))
  have hb := (preimage_real_bound rowlaw H).trans (inactive_concentration d ν hl hr hD ep degree positive ap ha)
  apply le_trans (measureReal_mono (μ:=P) (s₂:=W ∪ (row ⁻¹' H)) ?_)
    ((measureReal_union_le _ _).trans (add_le_add mb hb))
  rintro ⟨⟨seed,thr⟩,clocks⟩ ⟨u,hu,halt,large⟩
  by_contra out
  let w := originalTime idx clocks
  let p := activePrefix owner thr seed k ∅ (priorityList (Tuple.sort w))
  let ends := M-1-2*(ringsBy w p u:ℝ)
  let inactive := ∑ i,nonseedRow d seed u i (clocks i,thr i)
  have ew : |ends-M*Real.exp (-2*u)|≤e+1 := le_of_not_gt (fun gt =>
    out (Or.inl ⟨u,⟨hl.trans hu.1,hu.2⟩,halt,gt⟩))
  have eh : |inactive-meanProfile d ν a u|≤2*e+e/4 := le_of_not_gt (fun gt =>
    out (Or.inr ⟨u,hu,gt⟩))
  have tri := abs_sub (ends-M*Real.exp (-2*u)) (inactive-meanProfile d ν a u)
  have alg : (ends-M*Real.exp (-2*u))-(inactive-meanProfile d ν a u)=
      (ends-inactive)-(M*Real.exp (-2*u)-meanProfile d ν a u) := by ring
  rw [alg] at tri
  change 4*e+1< |(ends-inactive)-(M*Real.exp (-2*u)-meanProfile d ν a u)| at large
  linarith

end GTAll.Clocks
