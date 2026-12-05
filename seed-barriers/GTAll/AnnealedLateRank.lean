import GTAll.AnnealedBernsteinRank
import GTAll.PassageEvents

namespace GTAll.ERCenter
open GTAll.Rows Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.ERFixedMargin

/-- Charge a nonpositive queue value at one physical rank by its
actual variance and any positive deterministic lower bound for its mean. -/
theorem nonpositive_rank_tail {n : ℕ} (S : Finset (Fin n)) (t : ℕ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {e : ℝ} (ep : 0<e) (margin : e≤meanLine S ν μ t) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    let m : ℝ := Fintype.card {v : Fin n // v∉S}
    let q := erParameter ν μ t
    P.real {w | (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0}≤
      2*Real.exp (-(e^2)/(2*(m*q*(1-q)+e/3))) := by
  let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
  let q := erParameter ν μ t
  have qe : q=bin (μ.real {true}) t (thresholdCDF ν) := by
    rw [←threshold_crossing_real]
    exact congrArg ENNReal.toReal (threshold_binomial_parameter t ν μ).symm
  have bp := original_rank_bernstein n t S ν μ ep
  dsimp only at bp ⊢
  apply (measureReal_mono (s₂:={w | e≤|centeredCount S ν μ t w|}) ?_).trans
  · change P.real {w | e≤|(lastingCount S w.1 (fullTape S w.1 w.2) t:ℝ)-
        (Fintype.card {v : Fin n // v∉S}:ℝ)*q|}≤2*Real.exp (-(e^2)/(2*((Fintype.card {v : Fin n // v∉S}:ℝ)*q*(1-q)+e/3)))
    rw [qe]; exact bp
  · intro w hw
    change (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0 at hw
    rw [count_split] at hw
    exact le_trans (by linarith only [hw,margin] : e≤ -(centeredCount S ν μ t w)) (neg_le_abs _)

/-- Simultaneous lower-tail event on any deterministic band of ranks.
The union charges each actual queue event under the same joint law. -/
theorem nonpositive_rank_union {n : ℕ} (S : Finset (Fin n)) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (K : Finset ℕ) {C : ℝ}
    (each : ∀ t∈K,
      let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
      P.real {w | (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0}≤C) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    P.real {w | ∃ t∈K,(S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0}≤K.card*C := by
  let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
  let A (t : ℕ) := {w : (Fin n → ℕ) × Innovations n (Fin n) |
    (S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) t-t≤0}
  have union : {w | ∃ t∈K,w∈A t}=⋃ t∈K,A t := by ext w; simp
  change P.real {w | ∃ t∈K,w∈A t}≤_
  rw [union]
  exact (measureReal_biUnion_finset_le K A).trans ((sum_le_sum each).trans_eq (by simp [nsmul_eq_mul]))

end GTAll.ERCenter
