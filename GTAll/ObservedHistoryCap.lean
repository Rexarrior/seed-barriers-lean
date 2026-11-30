import GTAll.HistoryPrefix

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Clocks
open scoped Classical
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Compare arbitrary observations made at a data-dependent service horizon
    through the capped sequence of exposed pairs. A stopped history or a
    final extinction decision is an arbitrary measurable function of this
    observed history. Both experiments have the same external-data marginal. -/
theorem observed_cap (owner : E → V) (D : ℕ) (cap : ∀ i,(ownerRow owner i).card≤D)
    [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (choose : Ω → ReserveRule E) (valid : ∀ ω h R,R.Nonempty → choose ω h R∈R)
    (simple : (univ.filter (fun f : Perfect E => SimpleEnds owner f.val)).Nonempty)
    (t m : ℕ) (small : m≤t) (pop : 2*m≤Fintype.card E) (rank : Ω → ℕ) {η : ℝ}
    (over : μ.real {ω | m<rank ω}≤η) (event : Ω → List (E × E) → Prop)
    (meas : MeasurableSet {z : Ω × Perfect E | rank z.1≤m ∧ event z.1 (((reveal (choose z.1) z.2 m [] univ).reverse).take (rank z.1))}) :
    let H := univ.filter (fun f : Perfect E => SimpleEnds owner f.val)
    let P := (PMF.uniformOfFinset H simple).toMeasure
    let Q := (PMF.uniformOfFinset (univ : Finset (Perfect E)) (simple.mono (subset_univ _))).toMeasure
    let A := {z : Ω × Perfect E | event z.1 (((reveal (choose z.1) z.2 t [] univ).reverse).take (rank z.1))}
    |(μ.prod P).real A-(μ.prod Q).real A|≤(m:ℝ)*(2*((D+1)*D):ℕ)/((Fintype.card E:ℝ)-2*m+1)+η := by
  let H := univ.filter (fun f : Perfect E => SimpleEnds owner f.val)
  let P := (PMF.uniformOfFinset H simple).toMeasure
  let Q := (PMF.uniformOfFinset (univ : Finset (Perfect E)) (simple.mono (subset_univ _))).toMeasure
  let A := {z : Ω × Perfect E | event z.1 (((reveal (choose z.1) z.2 t [] univ).reverse).take (rank z.1))}
  let B := {z : Ω × Perfect E | rank z.1≤m ∧ event z.1 (((reveal (choose z.1) z.2 m [] univ).reverse).take (rank z.1))}
  let O : Set Ω := {w | m<rank w}
  have clean : B⊆A := by
    intro z hz; obtain ⟨r,e⟩ := hz
    change event z.1 _; rw [capped_observable (choose z.1) z.2 small _ r]; exact e
  have cover : A⊆B ∪ O ×ˢ (Set.univ : Set (Perfect E)) := by
    intro z h
    by_cases r : rank z.1≤m
    · exact Or.inl ⟨r,by rw [←capped_observable (choose z.1) z.2 small _ r]; exact h⟩
    · exact Or.inr ⟨lt_of_not_ge r,Set.mem_univ _⟩
  have transfer := conditioned_histories owner D cap μ choose valid simple m pop
    (fun w l => rank w≤m ∧ event w (l.reverse.take (rank w))) meas
  have estimates (G : Measure (Perfect E)) [IsProbabilityMeasure G] :
      (μ.prod G).real B≤(μ.prod G).real A ∧ (μ.prod G).real A≤(μ.prod G).real B+η := by
    refine ⟨measureReal_mono clean,(measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)⟩
    rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
    exact add_le_add_left over _
  dsimp only
  apply abs_le.mpr
  obtain ⟨ab,ba⟩ := abs_le.mp transfer
  change -_≤(μ.prod P).real A-(μ.prod Q).real A ∧ _
  change -_≤(μ.prod P).real B-(μ.prod Q).real B at ab
  change (μ.prod P).real B-(μ.prod Q).real B≤_ at ba
  exact ⟨by linarith only [ab,(estimates P).1,(estimates Q).2],by linarith only [ba,(estimates Q).1,(estimates P).2]⟩
end GTAll.Enumeration
