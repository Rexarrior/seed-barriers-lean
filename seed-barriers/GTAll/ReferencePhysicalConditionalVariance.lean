import GTAll.ReferenceFourthVarianceLimit
import GTAll.ReferenceOriginalPermutationLoss
import GTAll.ReferenceOriginalLargestWeight
import GTAll.ReferenceOriginalGaussianMass
import GTAll.ReferenceTrueBudget
import GTAll.QueueInstancePowers

namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter
open scoped Classical
set_option maxHeartbeats 1300000

local instance varianceOrderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance varianceOrderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

abbrev ReferenceOrderPoint := (n : ℕ) × (ReferenceInput n × Equiv.Perm (Fin n))
abbrev underlying (i : ReferenceOrderPoint) : EnvironmentPoint := ⟨i.1,i.2.1⟩

/-- True conditional variance of the column-hit reference on the original
graph, labels and order. All seeded components are removed at the actual
adaptive integer budget and the prescribed real stationary rank is floored. -/
theorem original_conditional_variance_limit {d : ℕ → ℝ} {c qmin B : ℝ} (cp : 0<c) (qp : 0<qmin)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (budget : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (valid : ∀ n r G,budget n r G≤n) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let M i := (v i).secondCount*(D i/N i)^2
    let mass i a := retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*a) ((D i/N i)^2*(v i).third) (F i)
    let w i := sqrt (N i/(q i*(D i)^3))
    let G (i : EnvironmentPoint) := (graph i.2.2).induce {j | i.2.1 j=1}
    let b (i : EnvironmentPoint) := budget i.1 i.2.1 (G i)
    let θ (i : ReferenceOrderPoint) := imageSet (prefixTemplate (⟨b (underlying i),Nat.lt_succ_of_le (valid _ _ _)⟩ : Fin (i.1+1))) i.2.2
    let Z (i : EnvironmentPoint) (u : (G i).ConnectedComponent) := (ordinaryBlock i.2.1 (G i) u).card
    let hit (i : ReferenceOrderPoint) := univ.filter fun v : (G (underlying i)).ConnectedComponent => θ i∈seedHit (ordinaryBlock i.2.1.1 (G (underlying i)) v)
    let a i := M i*mass i (b i)/w i
    let qmiss (i : EnvironmentPoint) (v : (G i).ConnectedComponent) := (1-D i/N i)^(⌊F i⌋₊*Z i v)
    ∀ X : ℝ,(∀ᶠ i in l,|((b i:ℝ)-k i)/w i|≤X) →
    Tendsto (fun i : ReferenceOrderPoint => let e := underlying i
      (a e)^2*∑ u∈univ \ hit i,(Z e u:ℝ)^2*qmiss e u*(1-qmiss e u))
      (environmentFilter (environmentWithOrder ν μ)) (𝓝 c) := by
  intro P l N D q v k F M mass w G b θ Z hit a qmiss X coord
  let L := environmentFilter (environmentWithOrder ν μ)
  have proj : Tendsto underlying L l := environment_order_projection ν μ
  have idx := environment_index_tendsto P
  have Lidx := idx.comp proj
  have shapes := original_reference_gaussian_mass cp qp Bp largeB pos lower upper ν μ label edge two (fun i => (b i:ℝ)) X coord
  have cap := bounded_reference_budget cp qp Bp largeB pos lower upper ν μ label edge two (fun i => (b i:ℝ)) X coord
  have missing := permuted_removed_cubic_vanishes cp qp (show 0≤c^2/qmin+|X| by positivity) pos lower upper ν μ label edge two budget valid cap
  have third := (original_environment_limits cp qp pos lower upper ν μ label edge two).2.1
  have inv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (component_window_rates pos lower upper).1
  have fourth := original_fourth_times_vanishing cp qp pos lower upper ν μ label edge two
    (fun n => (d n)⁻¹) (pos.mono fun _ h => (inv_pos.mpr h).le) inv
  have powers (e : EnvironmentPoint) (j : ℕ) : (∑ u : (G e).ConnectedComponent,(Z e u:ℝ)^j)=empiricalPower j e :=
    ordinary_power_any_enumeration e.2.1 (G e) _ j
  let ok := idx.eventually pos
  have domain : ∀ᶠ e in l,0<N e ∧ 0<D e ∧ 0≤D e/N e ∧ D e/N e≤1 ∧ (D e/N e*⌊F e⌋₊)*(D e)^3≤B := by
    filter_upwards [ok,idx.eventually_gt_atTop 0,idx.eventually edge] with e dp np re
    have nr : 0<N e := by dsimp [N]; exact_mod_cast np
    have bound := selected_floor_within_endpoint (v e) nr.le Bp.le (d:=D e)
    refine ⟨nr,dp,div_nonneg dp.le nr.le,?_,?_⟩
    · change d e.1/e.1≤1
      rw [←re]; exact measureReal_le_one
    · change D e/N e*(⌊F e⌋₊:ℝ)*(D e)^3≤B
      calc _ ≤ D e/N e*(B*N e/(D e)^4)*(D e)^3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (div_nonneg dp.le nr.le)) (pow_nonneg dp.le 3)
           _ = B := by field_simp [nr.ne',dp.ne']; ring
  apply fourth_price_variance_limit L (fun i => (G (underlying i)).ConnectedComponent) (fun i => Z (underlying i)) hit
    (fun i => ⌊F (underlying i)⌋₊) (fun i => D (underlying i)/N (underlying i)) (fun i => a (underlying i))
    (fun i => N (underlying i)) (fun i => D (underlying i)) B (s:=1/c^3) (by positivity) (proj.eventually domain)
  · simpa only [powers,Function.comp_def] using third.comp proj
  · apply (shapes.2.comp proj).congr'
    filter_upwards [proj.eventually domain,Lidx.eventually two] with i cond lowerQ
    let e := underlying i
    have nr := cond.1
    have dp := cond.2.1
    have qq : 0<q e := qp.trans_le lowerQ
    have ww : (w e)^2=N e/(q e*(D e)^3) := sq_sqrt (div_nonneg nr.le (mul_nonneg qq.le (pow_nonneg dp.le 3)))
    rw [powers]
    change (M e*mass e (b e))^2*(D e/N e)*⌊F e⌋₊*empiricalPower 3 e/(N e/(q e*(D e)^3))=
      (M e*mass e (b e)/w e)^2*(D e/N e*⌊F e⌋₊)*empiricalPower 3 e
    rw [div_pow,ww]; ring
  · apply missing.congr
    intro i
    dsimp only [hit]; rw [sum_filter]
  · simpa only [powers,Function.comp_def] using fourth.comp proj

end GTAll.Quenched
