import GTAll.ReferenceOriginalObservedSign
import GTAll.QuenchedPrintedReferenceWeak
import GTAll.QuenchedFullTapeReferenceEvent
import GTAll.QuenchedObservedCutGeometry
import GTAll.QueueCutoffAdmission
import GTAll.ConditionalTerminalL2
namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit GTAll.Revealment
open GTAll.Rows
open scoped Classical
attribute [local instance] errorSeedSpace errorSeedDiscrete testedWordOrderSpace testedWordOrderDiscrete
attribute [local irreducible] fullTapeReferenceEvent wordReferenceLaw orderMixture selectedCenter projectedCoefficients
set_option maxHeartbeats 1800000

private theorem uniform_order_test_congr {O : Type*} [Countable O] [Nonempty O]
    [MeasurableSpace O] [MeasurableSingletonClass O] (i j : Fintype O)
    (f g : O → ProbabilityMeasure ℝ) (eq : f=g) (A : Set ℝ) :
    (orderMixture (@PMF.uniformOfFintype O i _).toMeasure f : Measure ℝ).real A=
      (orderMixture (@PMF.uniformOfFintype O j _).toMeasure g : Measure ℝ).real A := by
  cases Subsingleton.elim i j
  cases eq
  rfl

attribute [local irreducible] PMF.uniformOfFintype imageSet prefixTemplate

/-- Sign and shrinking-strip limits for the actual uniform exact-size seed
and the common full-horizon physical word, at the deterministic rounded window budget. -/
theorem printed_full_tape_reference_sign_and_strip {d : ℕ → ℝ} (c qmin L B κ y A : ℝ) (largeA : 20<A) (cp : 0<c) (qp : 0<qmin)
    (kp : 0<κ) (kq : κ<qmin) (large : 1+16*c/qmin<L/2) (reach : 8*c*(L+1)≤B)
    (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2}) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (delay : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → Finset (Fin n) → Fin n → ℝ) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let G (i : EnvironmentPoint) := (graph i.2.2).induce {j | i.2.1 j=1}
    let w i := sqrt (N i/(q i*(D i)^3))
    let g n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let wn (n : ℕ) := sqrt (n/((ν n).real {2}*(d n)^3))
    let budget (n : ℕ) := min ⌊center n+y*wn n⌋₊ n
    let b (i : EnvironmentPoint) := budget i.1
    let a i := (v i).secondCount*(D i/N i)^2*retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*(b i)) ((D i/N i)^2*(v i).third) (F i)/w i
    let test (e : EnvironmentPoint) (A' : Set ℝ) := fullTapeReferenceEvent e.2.1 (G e)
      ⟨b e,Nat.lt_succ_of_le (min_le_right _ e.1)⟩ (delay e.1 e.2.1 (G e))
      (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e)) ⌊B*N e/(D e)^4⌋₊ ⌊F e⌋₊
      ((μ e.1).real {true}) measureReal_le_one (a e) A'
    let z e := ((b e:ℝ)-k e)/w e
    Tendsto (fun e => test e (Ioi (-z e))) l (𝓝 (standardCDF (y/sqrt c))) ∧
    ∀ err : EnvironmentPoint → ℝ,Tendsto err l (𝓝 0) → (∀ᶠ e in l,0≤err e) →
      Tendsto (fun e => test e {t | |z e+t|≤err e}) l (𝓝 0) := by
  intro P l N D q v k F G w g center wn budget b a test z
  let kk (e : EnvironmentPoint) : Fin (e.1+1) := ⟨b e,Nat.lt_succ_of_le (min_le_right _ e.1)⟩
  let seed (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := imageSet (prefixTemplate (kk e)) perm
  let law (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := wordReferenceLaw e.2.1 (G e) (seed e perm)
    (delay e.1 e.2.1 (G e) (seed e perm)) (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e))
    ⌊F e⌋₊ ⌊F e⌋₊ ((μ e.1).real {true}) measureReal_le_one (a e)
  let W (e : EnvironmentPoint) := if referenceGoodEvent c A (D e) (q e) e then
    orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure (law e)
    else (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ)
  have label := atoms.mono fun _ h => h.2.1
  have two := atoms.mono fun _ h => h.2.2
  have centers := original_empirical_center_matches_integer_window c qmin L B κ cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge
  have large' : 1+16*c/qmin<L := by linarith only [large,show 0≤16*c/qmin by positivity]
  have rounded := (printed_annealed_budget_coordinate y cp qp large' pos lower upper ν atoms).2
  have coord := rounded_budget_after_center_match P budget center wn k y rounded centers
  have close := coord.abs.eventually (gt_mem_nhds (lt_add_one |y|))
  have weak := original_word_conditional_weak cp qp Bp largeB pos lower upper ν μ label edge two
    (fun n _ _ => budget n) (fun n _ _ => min_le_right _ n) ord scan walk delay
    (|y|+1) (close.mono fun _ h => h.le) A largeA (fun e => ⌊F e⌋₊) (.of_forall (fun _ => le_rfl))
  have sign₁ := (moving_reference_half_lines l W cp weak z coord).1
  have sign₂ := moving_reference_small_ball l W cp weak z
  have idx := environment_index_tendsto P
  have equal : ∀ᶠ e in l,∀ A' : Set ℝ,MeasurableSet A' → (W e : Measure ℝ).real A'=test e A' := by
    filter_upwards [original_reference_good_event cp qp (lt_trans (by norm_num : (0:ℝ)<20) largeA) pos lower upper ν μ label edge two,
      original_cut_geometry cp qp Bp largeB pos lower upper ν μ label edge two,
      idx.eventually (rounded_early_cutoff (le_refl (0:ℝ)) pos lower upper),idx.eventually edge] with e good geom range bern
    have room : ⌊F e⌋₊≤⌊B*N e/(D e)^4⌋₊ := Nat.floor_mono geom.1.2.1.2
    have np : 0<(e.1:ℝ) := by exact_mod_cast range.1
    have hp : 0<(μ e.1).real {true} := bern.symm ▸ div_pos (zero_lt_one.trans_le range.2.1) np
    have p1 : (μ e.1).real {true}<1 := bern.symm ▸ range.2.2.1
    intro A' ma
    change referenceGoodEvent c A (D e) (q e) e at good
    simp only [W,if_pos good]
    have row := (full_tape_reference_event_mixture e.2.1 (G e) (kk e) (delay e.1 e.2.1 (G e))
      (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e)) _ _ room hp p1 (a e) A' ma).symm
    dsimp only [test,law,seed,kk]
    dsimp only [kk] at row
    refine Eq.trans ?_ row
    apply uniform_order_test_congr
    rfl
  refine ⟨sign₁.congr' (equal.mono fun e h => h _ measurableSet_Ioi),?_⟩
  intro err er en
  apply (sign₂ err coord er en).congr'
  filter_upwards [equal] with e h
  exact h _ (measurableSet_le ((measurable_const.add measurable_id).abs) measurable_const)
end GTAll.Quenched
