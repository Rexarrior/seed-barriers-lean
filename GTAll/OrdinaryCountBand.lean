import GTAll.ERMarkedVariance
import GTAll.ClockMoments

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks GTAll.Rows
open Classical

/-- Exact number of threshold-one labels, before exposing the ordinary
    induced graph and for arbitrary threshold support. -/
theorem threshold_one_count_law (n : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    let flag (r : ℕ) := decide (r=1)
    let Q := ν.map flag
    (Measure.pi (fun _ : Fin n => ν)).map (fun R => (univ.filter (fun i => R i=1)).card)=binomLaw (Fin n) Q := by
  let flag (r : ℕ) := decide (r=1)
  let Q := ν.map flag
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have law := (measurePreserving_pi (fun _ : Fin n => ν) (fun _ : Fin n => Q)
    (f:=fun _ => flag) (fun _ => ⟨measurable_of_countable _,rfl⟩)).map_eq
  unfold binomLaw
  change _=(Measure.pi (fun _ : Fin n => Q)).map _
  rw [←law,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1; funext R; simp [Function.comp_def,flag]

/-- Centred binomial payoff on the actual product distribution. -/
theorem binomial_centered_square (q : ℝ) (n : ℕ) :
    bin q n (fun k => ((k:ℝ)-n*q)^2)=(n:ℝ)*q*(1-q) := by
  let v (k : ℕ) := -((n:ℝ)*q)+k
  have moments := GTAll.Clocks.factorial_payoffs q n (-((n:ℝ)*q))
  have decomp : (fun k : ℕ => ((k:ℝ)-n*q)^2) = fun k => (v k*(v k-1))+v k := by
    funext k; dsimp [v]; ring
  have distribute (j : ℕ) (f g : ℕ → ℝ) : bin q j (fun k => f k+g k)=bin q j f+bin q j g := by
    induction j generalizing f g with
    | zero => rfl
    | succ j ih => simp only [bin,ih,ih (fun k => f (k+1)) (fun k => g (k+1))]; ring
  rw [decomp,distribute]
  change bin q n (fun k : ℕ => (-((n:ℝ)*q)+k)*(-((n:ℝ)*q)+k-1))+
    bin q n (fun k : ℕ => -((n:ℝ)*q)+k)=_
  rw [moments.2,moments.1]; ring

/-- Exact second moment behind d(1-M₁p)=c+Oₚ(√(d³/n)).
    The expectation is over the threshold-vector law; the induced
    component moments themselves are separate obligations. -/
theorem threshold_count_slack (n : ℕ) (np : 0<n) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {c d : ℝ} (dp : 0<d) (law : ν.real {1}=(1-c/d)/d) :
    let P := Measure.pi (fun _ : Fin n => ν)
    let M (R : Fin n → ℕ) := (univ.filter (fun i => R i=1)).card
    let q := ν.real {1}
    (∫ R,(d*(1-(M R:ℝ)*(d/n))-c)^2 ∂P)=d^4/n*q*(1-q) := by
  let flag (r : ℕ) := decide (r=1)
  let Q := ν.map flag
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let q := ν.real {1}
  let M (R : Fin n → ℕ) := (univ.filter (fun i => R i=1)).card
  let F (k : ℕ) := (d*(1-(k:ℝ)*(d/n))-c)^2
  have dist := threshold_one_count_law n ν
  have prob : Q.real {true}=q := by
    rw [show Q=ν.map flag from rfl,map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1; ext r; simp [flag]
  have rn : (n:ℝ)≠0 := by exact_mod_cast np.ne'
  have eq (k : ℕ) : F k=(d^2/n)^2*((k:ℝ)-n*q)^2+0 := by
    dsimp [F,q]; rw [law]
    field_simp [dp.ne',rn]; ring
  change (∫ R,F (M R) ∂Measure.pi (fun _ : Fin n => ν))=_
  rw [←integral_map (measurable_of_countable M).aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    dist,GTAll.ERCenter.binomial_integral,Fintype.card_fin,prob,funext eq,affine,binomial_centered_square]
  field_simp [rn]; ring

end GTAll.Quenched
