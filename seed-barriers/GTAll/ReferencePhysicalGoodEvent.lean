import GTAll.ReferenceProjectedInputs
import GTAll.ConditionOnOrdinaryCount

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Filter Topology Set Finset Real GTAll.Marks
open scoped Classical

/-- The paper's environmental event with the explicit logarithmic
component cutoff from the ordinary-component bound. Testing all ordinary
roots also defines the event on the empty ordinary graph. -/
def referenceGoodEvent (c A d q : ℝ) (i : EnvironmentPoint) : Prop :=
  projectedCoefficients c d q i=empiricalCoefficients i ∧
  ∀ u : Ordinary i.2.1,
    (ordinaryRootSize ((graph i.2.2).induce {v | i.2.1 v=1}) u:ℝ)≤
      (4*(A+1)/(c/2)^2)*d^2*log i.1

/-- No-change projections and the component cutoff hold together with
probability tending to one under the original graph and threshold law. -/
theorem original_reference_good_event {d : ℕ → ℝ} {c qmin A : ℝ} (cp : 0<c) (qp : 0<qmin) (Ap : 0<A)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    ∀ᶠ i : EnvironmentPoint in environmentFilter (referenceEnvironmentLaw ν μ),
      referenceGoodEvent c A (d i.1) ((ν i.1).real {2}) i := by
  let a := c/2
  have ap : 0<a := half_pos cp
  let C := 4*(A+1)/a^2
  have Cp : 0<C := by dsimp [C]; positivity
  let P := referenceEnvironmentLaw ν μ
  let l := environmentFilter P
  let cap (n : ℕ) := C*(d n)^2*log n
  let gap (n : ℕ) (r : Fin n → ℕ) := a/d n≤1-(Fintype.card (Ordinary r):ℝ)*(μ n).real {true}
  let D (n : ℕ) := {z : ReferenceInput n | gap n z.1 ∧ ∃ u : Ordinary z.1,cap n<(ordinaryRootSize ((graph z.2).induce {v | z.1 v=1}) u:ℝ)}
  have idx := environment_index_tendsto P
  have logs : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dg := (component_window_rates pos lower upper).1
  have bounds : ∀ᶠ n in atTop,(P n).real (D n)≤2*(n:ℝ)^(-A) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),dg.eventually_ge_atTop 1,logs.eventually_ge_atTop (2/C)] with n np d1 logn
    have dp := zero_lt_one.trans_le d1
    have size : 2≤cap n := by
      have L := (div_le_iff₀' Cp).mp logn
      have one : 1≤(d n)^2 := one_le_pow₀ d1
      have cost := mul_le_mul_of_nonneg_left one
        (mul_nonneg Cp.le ((div_nonneg (by norm_num) Cp.le).trans logn))
      dsimp only [cap]
      nlinarith only [L,cost]
    let R := Measure.pi (fun _ : Fin n => ν n)
    let Q := Measure.pi (fun _ : Address n (Fin n) => μ n)
    have b := conditioned_product_bound R Q Set.univ MeasurableSet.univ (D n) (D n).to_countable.measurableSet
      (by positivity : 0≤2*(n:ℝ)^(-A)) (fun r _ => show Q.real (Prod.mk r ⁻¹' D n)≤_ by
        by_cases g : gap n r
        · apply (measureReal_mono (μ:=Q) (fun y (h : (r,y)∈D n) => h.2)).trans
          apply ordinary_log_cutoff n n np r (μ n) ap dp _ g size
          simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin n => r i=1)
        · have empty : Prod.mk r ⁻¹' D n=∅ := by ext b; simp [D,g]
          rw [empty,measureReal_empty]; positivity)
    simpa only [Set.univ_prod_univ,cond_univ] using b
  have tiny := ((tendsto_rpow_neg_atTop Ap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 2
  rw [mul_zero] at tiny
  have price : Tendsto (fun n => (P n).real (D n)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => measureReal_nonneg) bounds tiny
  have safe : ∀ᶠ i : EnvironmentPoint in l,i.2∉D i.1 := by
    change Tendsto (fun n => (P n).real {z | ¬z∉D n}) atTop (𝓝 0)
    simpa only [not_not,setOf_mem_eq] using price
  have lim := (original_environment_limits cp qp pos lower upper ν μ label edge two).2.2.2
  have band := actual_coefficients_in_band cp qp pos lower upper ν μ label edge two
  filter_upwards [band,safe,idx.eventually pos,idx.eventually edge,
    lim.eventually (lt_mem_nhds (show a<c by dsimp [a]; linarith only [cp]))] with i fixed no dp rate slack
  refine ⟨fixed.2,?_⟩
  have card : (Fintype.card (Ordinary i.2.1):ℝ)=empiricalAtom 1 i :=
    congrArg (fun k : ℕ => (k:ℝ)) (Fintype.card_subtype (fun v => i.2.1 v=1))
  have g : gap i.1 i.2.1 := by
    dsimp only [gap]
    rw [card,rate]
    apply (div_le_iff₀ dp).mpr
    linarith only [slack]
  intro u
  exact le_of_not_gt fun h => no ⟨g,u,h⟩

end GTAll.Quenched
