import GTAll.CubicERFamily
import GTAll.FMIndependent

namespace GTAll.CubicPassage
open GTAll.CubicFold GTAll.ERFixedMargin GTAll.ERCenter GTAll.Rows GTAll.Marks GTAll.HitTimes GTAll.Endpoints GTAll.Clocks Finset MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

/-- The ER half of thm:cubic-passage under the exact graph law with uniform
    independent seed labels, for every admissible deterministic seed size. -/
theorem er_cubic_graph {B₀ B₁ K₀ L₀ L₁ q β γ : ℝ} (b0 : 0<B₀) (l0 : 0<L₀)
    (bands : (box B₀ B₁ K₀ L₀ L₁).Nonempty) (qp : 0<q) (bp : 0<β) (bq : β<q) (gp : 0<γ) (g1 : γ≤1) :
    ∃ T C : ℝ,0<T ∧ 0<C ∧ ∀ (d : ℕ → ℝ) (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)],
    Tendsto d atTop atTop → Tendsto (fun n : ℕ => d n^5/(n:ℝ)) atTop (𝓝 0) →
    (∀ᶠ n : ℕ in atTop,(ν n).real {0}=0 ∧ q≤(ν n).real {3} ∧
      (cubicB (erResponse (ν n) (d n)) (d n),cubicK (erResponse (ν n) (d n)) (d n),cubicL (erResponse (ν n) (d n)) (d n))∈box B₀ B₁ K₀ L₀ L₁) →
    ∀ᶠ n : ℕ in atTop,∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))],
      ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=d n/n → ∀ (a : ℕ) (admissible : a≤n),
      let H := cubicHeight (erResponse (ν n) (d n)) (d n)
      let t := ⌊β*n⌋₊
      let δ := (binomLaw (Fin t) μ).real {k | k<3}
      let P := (seeds (V:=Fin n) a (by simpa using admissible)).prod ((Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) μ))
      let Z := fun w : Finset (Fin n) × (((Fin n) → ℕ) × Innovations n (Fin n)) => ((closure (graph w.2.2.1) w.2.1 w.1).card:ℝ)
      ((a:ℝ)≤(1-γ)*(n*H) → P.real {w | T*n/d n^2<Z w}≤C*d n^4/n) ∧
      ((1+γ)*(n*H)≤a → P.real {w | (n:ℝ)-Z w>n*endpointMiss t (ν n) μ+(n:ℝ)^(2/3:ℝ) ∨
        Z w<n*((ν n).real {3}*(1-δ))-(n:ℝ)^(2/3:ℝ)}≤C*d n^4/n+2*Real.exp (-2*(n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨T,C,tp,cp,all⟩ := er_cubic_family b0 l0 bands qp bp bq gp g1
  refine ⟨T,C,tp,cp,?_⟩
  intro d ν _ growth sparse data
  filter_upwards [all d ν growth sparse data] with n tests
  intro _ _ μ _ rate a ha
  let t := ⌊β*n⌋₊
  let B := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure B := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have eq : B.real (Set.Ici 3)=1-B.real {k | k<3} := by
    rw [show Set.Ici (3:ℕ)=({k : ℕ | k<3})ᶜ by ext z; simp,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
  dsimp only
  constructor
  · intro low
    apply seed_budget_bound (V:=Fin n) a (by simpa using ha) _ (fun S => {w : ((Fin n) → ℕ) × Innovations n (Fin n) | T*n/d n^2<((closure (graph w.2.1) w.1 S).card:ℝ)})
    intro S hs
    exact (tests μ rate S).1 (by simpa only [hs] using low)
  · intro high
    apply seed_budget_bound (V:=Fin n) a (by simpa using ha) _ (fun S => {w : ((Fin n) → ℕ) × Innovations n (Fin n) |
      let z := ((closure (graph w.2.1) w.1 S).card:ℝ)
      (n:ℝ)-z>n*endpointMiss t (ν n) μ+(n:ℝ)^(2/3:ℝ) ∨ z<n*((ν n).real {3}*(1-B.real {k | k<3}))-(n:ℝ)^(2/3:ℝ)})
    intro S hs
    rw [←eq]
    exact (tests μ rate S).2 (by simpa only [hs] using high)
end GTAll.CubicPassage
