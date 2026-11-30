import GTAll.FixedSeedsER
import GTAll.SeedMixtureBound

namespace GTAll.ERFixedMargin

open Filter MeasureTheory GTAll.ERCenter GTAll.Rows GTAll.HitTimes GTAll.Marks GTAll.Endpoints GTAll.Clocks
open scoped Topology
set_option autoImplicit false

theorem seed_budget_bound {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)] (a : ℕ) (ha : a≤Fintype.card V)
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Finset V → Set Ω) {C : ℝ}
    (bound : ∀ S,S.card=a → P.real (E S)≤C) : ((seeds a ha).prod P).real {w | w.2∈E w.1}≤C := by
  classical
  have inc : {w : Finset V × Ω | w.2∈E w.1} ⊆ ⋃ S : Finset V,({S}:Set (Finset V)) ×ˢ E S := by
    rintro ⟨S,x⟩ h; exact Set.mem_iUnion.mpr ⟨S,rfl,h⟩
  apply (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  simp only [measureReal_prod_prod]
  apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun S => (seeds a ha).real {S}*C) (fun S _ => ?_)).trans_eq
  · rw [←Finset.sum_mul,sum_measureReal_singleton]; simp
  · by_cases ok : S.card=a
    · exact mul_le_mul_of_nonneg_left (bound S ok) measureReal_nonneg
    · have z : (seeds a ha).real {S}=0 := by
        rw [measureReal_def,seeds,PMF.toMeasure_uniformOfFinset_apply _ _ (measurableSet_singleton S)]
        simp [seedOptions,ok]
        left; apply Finset.filter_eq_empty_iff.mpr
        intro x hx eq
        exact ok (eq ▸ (Finset.mem_powersetCard.mp hx).2)
      simp [z]

/-- The fixed-margin theorem for actual independent-edge bootstrap closure,
    including uniform independent seed labels and the full sequence regime. -/
theorem independent_edges (c q γ β : ℝ) (hc : 0<c) (hq : 0<q) (hγ : 0<γ) (bp : 0<β) (bq : β<q)
    (d : ℕ → ℝ) (grows : Tendsto d atTop atTop) (sparse : Tendsto (fun n : ℕ => d n^5/(n:ℝ)) atTop (𝓝 0)) :
    ∃ B C : ℝ,0<B ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))],
    ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],ν.real {0}=0 → ν.real {1}=(1-c/d n)/d n → q≤ν.real {2} →
    ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=d n/n →
    ∀ (a : ℕ) (admissible : a≤n),
    let A := c^2/(2*(ν.real {2}-ν.real {1})*d n^4)
    let t := ⌊β*n⌋₊
    let P := (seeds (V:=Fin n) a (by simpa using admissible)).prod ((Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ))
    let T := fun w : Finset (Fin n) × (((Fin n) → ℕ) × Innovations n (Fin n)) => ((closure (graph w.2.2.1) w.2.1 w.1).card:ℝ)
    ((a:ℝ)≤(1-γ)*n*A → P.real {w | B*n/d n^3<T w}≤C*d n^5/n) ∧
      ((1+γ)*n*A≤a → P.real {w | (n:ℝ)-T w>n*endpointMiss t ν μ+(n:ℝ)^(2/3:ℝ) ∨
        T w<n*endpointTwo t ν μ-(n:ℝ)^(2/3:ℝ)}≤C*d n^5/n+2*Real.exp (-2*(n:ℝ)^(1/3:ℝ))) := by
  obtain ⟨B,C,bp',cp,all⟩ := fixed_seed_er c q γ β hc hq hγ bp bq
  refine ⟨B,C,bp',cp,?_⟩
  filter_upwards [paper_regime grows sparse all] with n estimates
  intro _ _ ν _ zero one two μ _ rate a ha
  have lower := fun S => (estimates ν zero one two μ rate S).1
  have upper := fun S => (estimates ν zero one two μ rate S).2
  constructor
  · intro low
    apply seed_budget_bound (V:=Fin n) a (by simpa using ha) _ (fun S => {w : ((Fin n) → ℕ) × Innovations n (Fin n) | B*n/d n^3<((closure (graph w.2.1) w.1 S).card:ℝ)})
    intro S hs
    exact lower S (by simpa only [hs] using low)
  · intro high
    apply seed_budget_bound (V:=Fin n) a (by simpa using ha) _ (fun S => {w : ((Fin n) → ℕ) × Innovations n (Fin n) |
      let T := ((closure (graph w.2.1) w.1 S).card:ℝ)
      (n:ℝ)-T>n*endpointMiss ⌊β*n⌋₊ ν μ+(n:ℝ)^(2/3:ℝ) ∨ T<n*endpointTwo ⌊β*n⌋₊ ν μ-(n:ℝ)^(2/3:ℝ)})
    intro S hs
    exact upper S (by simpa only [hs] using high)

end GTAll.ERFixedMargin
