import GTAll.AnnealedCenteredTransform

namespace GTAll.ERCenter
open Finset MeasureTheory Complex GTAll.Marks GTAll.Rows
open Classical

/-- Finite Gaussian characteristic approximation for the actual graph count
at one rank, with error twice the absolute frequency times the variance
at that frequency. -/
theorem original_gaussian_rank_error {V : Type*} [Fintype V] [DecidableEq V] (n t : ℕ)
    (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {u : ℝ} (small : |u|≤1) :
    let m := Fintype.card {v : V // v∉S}
    let q := bin (μ.real {true}) t (thresholdCDF ν)
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
    let v : ℝ := m*q*(1-q)*u^2
    ‖(∫ w,Complex.exp ((((X w:ℝ)-m*q)*u:ℝ)*I) ∂P)-Complex.exp (-(v:ℂ)/2)‖≤2*|u| *v := by
  let m := Fintype.card {v : V // v∉S}
  let q := bin (μ.real {true}) t (thresholdCDF ν)
  let b := hitLaw t t ν μ
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have eq : b.real {true}=q := threshold_crossing_real t ν μ
  have lo : 0≤q := eq ▸ measureReal_nonneg
  have hi : q≤1 := eq ▸ measureReal_le_one
  let row := (1-(q:ℂ))*Complex.exp (((-q*u:ℝ):ℂ)*I)+(q:ℂ)*Complex.exp ((((1-q)*u:ℝ):ℂ)*I)
  have f := original_centered_count_transform n t S ν μ u
  dsimp only at f ⊢
  rw [f]
  change ‖row^m-Complex.exp (-((m*q*(1-q)*u^2:ℝ):ℂ)/2)‖≤2*|u| *(m*q*(1-q)*u^2)
  have h := gaussian_product_error (fun _ : Fin m => q) (fun _ => u)
    (fun _ => lo) (fun _ => hi) (fun _ => le_rfl) small
  dsimp only at h
  simp only [prod_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have eqV : (m:ℝ)*q*(1-q)*u^2=(m:ℝ)*(q*(1-q)*u^2) := by ring
  rw [eqV,Complex.ofReal_mul,Complex.ofReal_natCast]
  exact h

end GTAll.ERCenter
