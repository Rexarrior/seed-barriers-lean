import GTAll.AnnealedFirstMaximizer
namespace GTAll.ERCenter
open Real Set Filter MeasureTheory GTAll.Rows GTAll.Marks

/-- Both equalities in eq:er-reference-var for the variance of the true
graph marking variable, at the least maximizing integer and rounded count. -/
theorem actual_marked_variance_at_first_grid_max (c q L : ℝ) (cp : 0<c) (qp : 0<q)
    (large : 1+16*c/q<L) :
    ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=d/n →
    let g := thresholdCDF ν
    let t := firstGridMax (height n (d/n) g) (cutoff L n d)
    let C := height n (d/n) g t
    let k := roundedSeeds C
    let Q := bin (d/n) t g
    k≤n ∧ ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      (θ : Measure (Finset (Fin n))) [IsProbabilityMeasure θ],(∀ᵐ S ∂θ,S.card=k) →
    let V := markedSeedVariance n t k ν μ θ
    V=((n:ℝ)-k)*Q/(1-Q) ∧ V=(t-C+(C-k)*Q)/(1-Q) ∧
      |V/(n*(c/(s g*d^3)))-1|≤(4/c*(4*L^2+c*L+24*L^2/q+L+2)+6*L+2)*(1/d+d^3/n) := by
  obtain ⟨U,V,_,_,bound⟩ := er_center c q L cp qp large
  filter_upwards [bound] with d rows n hn ν iν at0 at1 at2 μ iμ rate g t C k Q
  obtain ⟨j,z,ct,law⟩ := rows n hn ν at0 at1 at2 μ rate
  have eq : t=j := first_grid_max_of_center ct
  have kt := ct.admissible
  have vi := ct.variance
  rw [←eq] at kt vi
  refine ⟨kt,?_⟩
  intro m h θ iθ card
  have valid : t≤cutoff L n d := by rw [eq]; exact ct.interior.2.le
  have row := law t valid k kt θ card
  dsimp only at row vi ⊢
  exact ⟨row,row.trans vi.1,by rw [row]; exact vi.2⟩
end GTAll.ERCenter
