import GTAll.QuenchedFiniteClosurePresentation
import GTAll.QuenchedObservedCutData
import GTAll.QuenchedPhysicalCutRectangle
import GTAll.QuenchedObservedCutGeometry
import GTAll.QuenchedObservedCutRankRoom
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Marks GTAll.Service GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.GaussianLimit
open Classical
attribute [local instance 2000] minimumFinEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] selectedCenter projectedCoefficients graphFromObservation closure frozenQueueStatistic earlyGraphSupremum fullTapeReferenceEvent
set_option maxHeartbeats 2400000

private theorem edge_coin_from_true (μ : Measure Bool) [IsProbabilityMeasure μ] {p : ℝ}
    (pp : 0≤p) (p1 : p≤1) (atom : μ.real {true}=p) : μ=coin p p1 := by
  have t := atom.trans (coin_atom p pp p1 true).symm
  apply ext_iff_measureReal_singleton.mpr
  intro v
  cases v with
  | true => exact t
  | false =>
    rw [show ({false}:Set Bool)=({true}:Set Bool)ᶜ by ext v; cases v <;> simp]
    simp only [measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one,t]

/-- The observed-cut discrepancy at the actual integer budget on the
actual graph is eventually paid by the three physical probability terms and
three deterministic prices. All entrance and curvature conditions are proved. -/
theorem original_cut_terminal_approximation {d : ℕ → ℝ} {c qmin B L κ : ℝ} (y : ℝ)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (ku : κ≤1) (Ln : 0≤L)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (reach : 8*c*(L+1)≤B)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n) :
    let l := environmentFilter (referenceEnvironmentLaw ν μ)
    let q n := (ν n).real {2}
    let X := |y|+1
    let lo := 1/(2*c)/2
    let U := 1+2/c
    let g := 2/c
    let A := 1/lo+g*X/qmin
    let T₃ := 2/c^3
    let C := X*(1+g*(1/lo+U*B))+g^2*X^2/(2*qmin)+U^2/2
    ∀ᶠ i : EnvironmentPoint in l,
      let n := i.1
      let D := d n
      let ℓ := log n
      let z := cutCoordinate i.2 c D (q n) B y
      let test := observedCutTest i.2 c D (q n) B y (μ n)
      let middle := observedCutMiddle i.2 c D (q n) B y L κ (μ n)
      let u := observedCutTolerance i.2 c D (q n) B y
      let err := observedCutTail i.2 c D (q n) B y
      let short := (32*B/c^3)*D^5/n
      let far := 16*(A+U*B)^2*B*T₃/(qmin*sqrt qmin*lo^2*B^2*D/(16*ℓ^4))^2
      let near := (128*(A+2*U*B)^2*4+32*(2*U*B)^2)*B*T₃/ℓ
      |observedCutTerminal i.2 c D (q n) B y (μ n) ⌈κ*n⌉₊-test (Ioi (-z))|≤middle+short+
        (far+err+near+test {a | |z+a|≤u+C/D+1/sqrt ℓ}) := by
  intro l q X lo U g A T₃ C
  let env := referenceEnvironmentLaw ν μ
  have idx := environment_index_tendsto env
  have label := atoms.mono fun _ h => h.2.1
  have two := atoms.mono fun _ h => h.2.2
  have shifted := (observed_shifted_prefix_coordinates y cp qp Bp largeB pos lower upper ν μ label edge two).2
  have close := shifted.abs.eventually (gt_mem_nhds (lt_add_one |y|))
  filter_upwards [idx.eventually (observed_cut_rank_room Bp cp kp ku pos lower upper),
    idx.eventually ((component_window_rates pos lower upper).1.eventually_ge_atTop 2),
    idx.eventually atoms,idx.eventually edge,actual_coefficients_in_band cp qp pos lower upper ν μ label edge two,
    original_cut_geometry cp qp Bp largeB pos lower upper ν μ label edge two,
    actual_selected_prefix_queue_admission y cp qp Bp largeB pos lower upper ν μ atoms edge,close]
    with i range d2 atom bern ib geom admiss nearBudget
  let n := i.1
  let z := i.2
  let H := (graph z.2).induce {j | z.1 j=1}
  let D := d n
  let w := sqrt (n/(q n*D^3))
  let v := empiricalCoefficients i
  let theta := selectedCenter (projectedCoefficients c D (q n) i) n D B
  let k := observedCutBudget (prefixObservation z) c D (q n) B y
  let u := observedCutTolerance z c D (q n) B y
  obtain ⟨np,d1,p1,d7,_,bigD,lg,sz,delta,room,apart⟩ := range
  have dp := zero_lt_one.trans_le d1
  have count : v.firstCount*(D/n)≤1 := by
    have b := (abs_le.mp ib.1.1).1
    change -(c/8)≤D*(1-v.firstCount*(D/n))-c at b
    have h : 0≤D*(1-v.firstCount*(D/n)) := by linarith only [b,cp]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left dp).mp h)
  have wp : 0<w := sqrt_pos.mpr (div_pos np (mul_pos (qp.trans_le atom.2.2) (pow_pos dp 3)))
  have close' : |(k.val:ℝ)-theta.1|≤X*w := by
    have keq : k.val=min ⌊theta.1+y*w⌋₊ n := by
      simp only [k,observedCutBudget,prefix_observed_center_exact,theta,n,z,D,w]
    rw [keq]
    change |((min ⌊theta.1+y*w⌋₊ n:ℕ)-theta.1)/w|<X at nearBudget
    rw [abs_div,abs_of_pos wp] at nearBudget
    exact ((div_lt_iff₀ wp).mp nearBudget).le
  have spec := physical_terminal_on_cut_rectangle (u:=u) (kH:=theta.1) (F:=theta.2) (X:=X)
    (Nat.le_of_lt_succ k.isLt) z.1 H admiss.1 (cutOrders z.1 H) (fun _ => le_rfl)
    np d2 p1 cp qp atom.2.2 measureReal_le_one Bp lg (by dsimp only [X]; positivity) d7 Ln reach bigD
    ⌈κ*n⌉₊ sz delta room (apart _ count)
  have pay := spec ib.1 geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1 geom.2.2.2.2 close'
  let vclip := projectedCoefficients c D (q n) i
  have coef : vclip=empiricalCoefficients i := ib.2
  let Q := μ n
  have same : Q=coin (D/n) p1.le := edge_coin_from_true Q (div_nonneg dp.le np.le) p1.le bern
  dsimp only
  unfold observedCutTerminal observedCutTest observedCutMiddle observedCutTail cutCoordinate
  simp only [dif_pos p1]
  -- Leave the selected center fixed while identifying the empirical multiplier.
  have co₂ := congrArg ReferenceCoefficients.secondCount ib.2
  have coS := congrArg ReferenceCoefficients.susceptibility ib.2
  have co₃ := congrArg ReferenceCoefficients.third ib.2
  change μ i.1=coin (d i.1/i.1) p1.le at same
  let proj := projectedCoefficients c (d i.1) (q i.1) (⟨i.1,i.2⟩ : EnvironmentPoint)
  change proj.secondCount=(empiricalCoefficients i).secondCount at co₂
  change proj.susceptibility=(empiricalCoefficients i).susceptibility at coS
  change proj.third=(empiricalCoefficients i).third at co₃
  dsimp only [proj] at co₂ coS co₃
  simp only [prefix_observed_center_exact,bern,co₂,coS,co₃]
  have samePi {I : Type} [Fintype I] : (Measure.pi (fun _ : I => μ i.1))=Measure.pi (fun _ : I => coin (d i.1/i.1) p1.le) :=
    congrArg (fun m : Measure Bool => Measure.pi (fun _ : I => m)) same
  simp only [samePi]
  simp only [k,observedCutBudget,prefix_observed_center_exact,z,n,D,q,theta,u] at pay
  simp only [observedCutBudget,prefix_observed_center_exact,q]
  simp only [fin_closure_canonical] at pay ⊢
  exact pay
end GTAll.ERCenter
