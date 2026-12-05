import GTAll.QuenchedShiftedQueueAdmission
import GTAll.QuenchedPrintedBudgetCoordinate
import GTAll.QuenchedOriginalCenterMatchLimit
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Rows
open scoped Classical
attribute [local instance] queueCutPerm queueCutPermDiscrete
set_option maxHeartbeats 1250000

/-- Actual early-queue admission at the deterministic printed budget. -/
theorem printed_budget_queue_admission {d : ℕ → ℝ} (c qmin L B κ x : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let P := referenceEnvironmentLaw ν μ
    let q n := (ν n).real {2}
    let H (i : EnvironmentPoint) := (graph i.2.2).induce {v | i.2.1 v=1}
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let a (n : ℕ) := min ⌊C n+x*w n⌋₊ n
    ∀ᶠ i : EnvironmentPoint in environmentFilter P,(∀ v,0 < i.2.1 v) ∧
        |d i.1*(1-(Fintype.card (Ordinary i.2.1):ℝ)*(d i.1/i.1))-c|≤c/8 ∧
        ordinaryPower (H i) 2≤2*i.1/c ∧ ordinaryPower (H i) 3≤2*i.1*(d i.1)^2/c^3 ∧
        (a i.1:ℝ)≤(c^2/qmin+(|x|+1))*i.1/(d i.1)^4 := by
  intro P q H w g C a
  have label := atoms.mono (fun _ h => h.2.1)
  have two := atoms.mono (fun _ h => h.2.2)
  have band := actual_coefficients_in_band cp qp pos lower upper ν μ label edge two
  let k (i : EnvironmentPoint) := (selectedCenter (projectedCoefficients c (d i.1) (q i.1) i) i.1 (d i.1) B).1
  have centers := original_empirical_center_matches_integer_window c qmin L B κ cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge
  have large' : 1+16*c/qmin<L := by linarith only [large,show 0≤16*c/qmin by positivity]
  have rounded := (printed_annealed_budget_coordinate x cp qp large' pos lower upper ν atoms).2
  have shifted := rounded_budget_after_center_match P a C w k x rounded centers
  have near := shifted.abs.eventually (gt_mem_nhds (lt_add_one |x|))
  have limit := bounded_reference_budget cp qp Bp largeB pos lower upper ν μ label edge two
    (fun i => (a i.1:ℝ)) (|x|+1) (by
      simpa only [k,w,q] using near.mono fun i h => h.le)
  have positive : ∀ᶠ i : EnvironmentPoint in environmentFilter P,∀ v,0 < i.2.1 v := by
    change Tendsto _ atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [atoms] with n row
    have law := (original_prefix_observation_supported (n:=n) (ν n) (μ n) row.1).mono (fun _ h => h.1)
    exact (congrArg ENNReal.toReal (ae_iff.mp law)).symm
  filter_upwards [positive,band,limit] with i p b size
  refine ⟨p,?_,b.1.2.2.1.2,b.1.2.2.2.2,?_⟩
  · simpa only [Ordinary,Fintype.card_subtype,empiricalCoefficients,empiricalAtom] using b.1.1
  · simpa only [abs_of_nonneg (by positivity : 0≤|x|+1)] using size
end GTAll.ERCenter
