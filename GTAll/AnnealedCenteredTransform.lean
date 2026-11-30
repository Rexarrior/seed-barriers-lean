import GTAll.AnnealedCountTransform
import GTAll.AnnealedIndependentFactors

namespace GTAll.ERCenter
open Finset MeasureTheory Complex GTAll.Marks GTAll.Rows
open Classical

/-- Centered characteristic function at any deterministic rank of the
original graph marking process. Both the centering and the finite trial
count are the exact ones for this seed population. -/
theorem original_centered_count_transform {V : Type*} [Fintype V] [DecidableEq V] (n t : ℕ)
    (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (u : ℝ) :
    let m := Fintype.card {v : V // v∉S}
    let q := bin (μ.real {true}) t (thresholdCDF ν)
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
    (∫ w,Complex.exp ((((X w:ℝ)-m*q)*u:ℝ)*I) ∂P)=
      ((1-(q:ℂ))*Complex.exp (((-q*u:ℝ):ℂ)*I)+(q:ℂ)*Complex.exp ((((1-q)*u:ℝ):ℂ)*I))^m := by
  let m := Fintype.card {v : V // v∉S}
  let q := bin (μ.real {true}) t (thresholdCDF ν)
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let X (w : (V → ℕ) × Innovations n V) := lastingCount S w.1 (fullTape S w.1 w.2) t
  let v : ℂ := (u:ℂ)*I
  let j : ℂ := -(q:ℂ)*v
  have eq (x : ℕ) : Complex.exp ((((x:ℝ)-m*q)*u:ℝ)*I)=(Complex.exp j)^m*(Complex.exp v)^x := by
    rw [←Complex.exp_nat_mul,←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    dsimp only [j,v]; push_cast; ring
  have f := original_marked_count_transform n t S ν μ (Complex.exp v)
  dsimp only at f ⊢
  change (∫ w,Complex.exp ((((X w:ℝ)-m*q)*u:ℝ)*I) ∂P)=_
  simp_rw [eq]
  rw [integral_const_mul,f,←mul_pow]
  congr 1
  have base : Complex.exp (((-q*u:ℝ):ℂ)*I)=Complex.exp j := by congr 1; dsimp only [j,v]; push_cast; ring
  have shifted : Complex.exp ((((1-q)*u:ℝ):ℂ)*I)=Complex.exp j*Complex.exp v := by
    rw [←Complex.exp_add]; congr 1; dsimp only [j,v]; push_cast; ring
  rw [base,shifted]
  ring

end GTAll.ERCenter
