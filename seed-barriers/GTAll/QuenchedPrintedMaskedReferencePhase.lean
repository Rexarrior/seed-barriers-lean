import GTAll.QuenchedPrintedReferenceWeak
import GTAll.QuenchedPrintedMaskProbability
import GTAll.QuenchedMaskedActualOrderPhase
import GTAll.QuenchedMaskedCharacteristicLimit
namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit GTAll.Revealment GTAll.Rows GTAll.Clocks ProbabilityTheory
open scoped Classical
attribute [local instance] weakWordOrderSpace weakWordOrderDiscrete errorSeedSpace errorSeedDiscrete maskedRefSeedMeas maskedRefSeedDisc
attribute [local instance 2000] printedFinEq
attribute [local irreducible] graphModel graphInitial graphWalk seeds imageSet height
attribute [local irreducible] wordReferenceLaw selectedCenter projectedCoefficients orderMixture fixedSeedLaw manuscriptDeadlineMask
set_option maxHeartbeats 2600000

private theorem char_uniform_orders_recounted {O : Type*} [Countable O] [Nonempty O]
    [MeasurableSpace O] [MeasurableSingletonClass O] (i j : Fintype O) (f g : O → ProbabilityMeasure ℝ)
    (eq : f=g) (t : ℝ) :
    charFun (orderMixture (@PMF.uniformOfFintype O i _).toMeasure f : Measure ℝ) t=
      charFun (orderMixture (@PMF.uniformOfFintype O j _).toMeasure g : Measure ℝ) t := by
  cases Subsingleton.elim i j
  cases eq
  rfl

private theorem equal_uniform_order_laws {O : Type*} [Countable O] [Nonempty O]
    [MeasurableSpace O] [MeasurableSingletonClass O] (i j : Fintype O) (f g : O → ProbabilityMeasure ℝ)
    (eq : f=g) :
    orderMixture (@PMF.uniformOfFintype O i _).toMeasure f=
      orderMixture (@PMF.uniformOfFintype O j _).toMeasure g := by
  cases Subsingleton.elim i j
  cases eq
  rfl

/-- The characteristic mean of the masked deterministic-budget reference
converges in mean square on the original graph/threshold environment. -/
theorem printed_masked_reference_phase_l2 {d : ℕ → ℝ} (c qmin L B κ x A K₀ a₀ C₀ C_m t : ℝ) (ap : 0<a₀) (Cp : 0<C₀) (mp : 0<C_m) (largeA : 20<A) (Kp : B≤K₀)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let P := referenceEnvironmentLaw ν μ
    let _l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let G (i : EnvironmentPoint) := (graph i.2.2).induce {j | i.2.1 j=1}
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let wn (n : ℕ) := sqrt (n/((ν n).real {2}*(d n)^3))
    let budget n := min ⌊C n+x*wn n⌋₊ n
    let b (i : EnvironmentPoint) := budget i.1
    let w i := sqrt (N i/(q i*(D i)^3))
    let a i := (v i).secondCount*(D i/N i)^2*retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*(b i)) ((D i/N i)^2*(v i).third) (F i)/w i
    let seed (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := imageSet
      (prefixTemplate (⟨b e,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (e.1+1))) perm
    let f (e : EnvironmentPoint) := ⌈K₀*N e/(q e*(D e)^4)⌉₊
    let _law (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := wordReferenceLaw e.2.1 (G e) (seed e perm)
      (fun _ => 0) (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e))
      (f e) ⌊F e⌋₊ ((μ e.1).real {true}) measureReal_le_one (a e)
    let σ (e : EnvironmentPoint) := fixedSeedLaw (n:=e.1) (a:=b e) (min_le_right _ _)
    let mask (e : EnvironmentPoint) (S : Finset (Fin e.1)) := decide (manuscriptDeadlineMask
      (graphModel e.2.1 (G e) S (fun _ => 0) (labelOrder (scan e.1)) (graphWalk e.2.1 (G e) (walk e.1 e.2.1 (G e))) e.1 (e.1+1) none)
      (graphInitial e.2.1 (G e) S (labelOrder (ord e.1))) c (D e) (q e) B (4*(A+1)/(c/2)^2) a₀ C₀ C_m (k e))
    let m (e : EnvironmentPoint) := ∫ S : ExactSeeds e.1 (b e),if mask e S.val then
      charFun (wordReferenceLaw e.2.1 (G e) S.val (fun _ => 0) (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e))
        (f e) ⌊F e⌋₊ ((μ e.1).real {true}) measureReal_le_one (a e) : Measure ℝ) t else 1 ∂σ e
    let normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩
    Tendsto (fun n => ∫ e,‖m ⟨n,e⟩-charFun (normal : Measure ℝ) t‖^2 ∂P n) atTop (𝓝 0) := by
  intro P l N D q v k F G g C wn budget b w a seed f law σ mask m normal
  let raw (e : EnvironmentPoint) := orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure (law e)
  have gated := printed_budget_physical_reference_weak c qmin L B κ x A K₀ largeA Kp cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge ord scan walk
  have weak : Tendsto raw l (𝓝 normal) := by
    apply gated.congr'
    filter_upwards [original_reference_good_event cp qp (lt_trans (by norm_num : (0:ℝ)<20) largeA) pos lower upper ν μ
      (atoms.mono fun _ h => h.2.1) edge (atoms.mono fun _ h => h.2.2)] with e ok
    rw [if_pos ok]
    apply equal_uniform_order_laws
    rfl
  let θ (e : EnvironmentPoint) := seeds (V:=Fin e.1) (b e) (by simpa only [Fintype.card_fin] using min_le_right ⌊C e.1+x*wn e.1⌋₊ e.1)
  let u (e : EnvironmentPoint) := (θ e).real {S | mask e S=false}
  have rejects := private_mask_at_printed_window_budget c qmin L B κ x A a₀ C₀ C_m
    (lt_trans (by norm_num : (0:ℝ)<20) largeA) ap Cp mp cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge ord scan walk
  have loss : Tendsto (fun n => ∫ e,u ⟨n,e⟩ ∂P n) atTop (𝓝 0) := by
    simpa only [u,θ,mask,decide_eq_false_iff_not] using rejects
  apply masked_reference_characteristic_l2 P raw normal weak t m u _ _ loss
  · intro e
    letI : IsProbabilityMeasure (θ e) := by dsimp only [θ]; infer_instance
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  · intro e
    have row := masked_phase_against_uniform_order_reference (k:=b e) (min_le_right _ _) e.2.1 (G e) (ord e.1) (scan e.1)
      (walk e.1 e.2.1 (G e)) (f e) ⌊F e⌋₊ (a e) ((μ e.1).real {true}) t measureReal_le_one (mask e)
    dsimp only at row
    refine le_trans ?_ row
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖m e-z‖)
    apply char_uniform_orders_recounted
    rfl
end GTAll.Quenched
