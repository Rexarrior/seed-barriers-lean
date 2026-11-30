import GTAll.QuenchedUniformPassingBridge
namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Clocks GTAll.Energy GTAll.Revealment GTAll.Marks
open Classical
local instance (priority := 2000) maskedBridgeFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance seedBridgeMeas {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance seedBridgeDisc {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1000000

/-- Both losses in (qc-phasebridge) on a single original edge/clock realization.
The first masks both phases. The scalar comparison keeps the reference on
the entire good environment, including its failing individual seed sets. -/
noncomputable def physicalBridgeCosts {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {i // r i=1})
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d q c B J K₀ kH F t v : ℝ)
    (edge : d/n<1) (pass good : Bool) : ℝ × ℝ :=
  let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S.val (labelOrder ord)
  let z (i : H.ConnectedComponent) := (members M i).card
  let S₂ := ∑ i,(z i:ℝ)^2
  let S₃ := ∑ i,(z i:ℝ)^3
  let M₂ := ((univ.filter (fun i => r i=2)).card:ℝ)
  let p := d/n
  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*M.slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/d^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let N := withCaps M cap K
  let I := randomEdges M.slow
  let U := PhysicalCell (Fin n) K (Fintype.card (Fin n))
  let P := (Measure.pi (fun _ : ↥I⊕U => coin p edge.le)).prod (clockProduct n)
  let s := initial order ∅
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*d^3))
  let b (x : Bits (↥I⊕U)) := liftFree I (fun i => x (.inl i))
  let A (ω : Fin n → ℝ) := through (withDelay N ω) τ
  let X (y : Bits (↥I⊕U) × (Fin n → ℝ)) := originalField (A y.2) order (b y.1) τ p α
  let Z (y : Bits (↥I⊕U) × (Fin n → ℝ)) := α*((ordinaryMass z s.seen K (wordColumns M
    (physicalWord (A y.2) (b y.1) K (Fintype.card (Fin n)) s (fun i => y.1 (.inr i)))) ⌊F⌋₊:ℝ)-expectedMass M s.seen p ⌊F⌋₊)

  let actual y := if pass then X y else 0
  let sharp y := if pass then Z y else 0
  let reference y := if good then Z y else 0
  (∫ y,‖unitPhase t w (actual y)-unitPhase t w (sharp y)‖^2 ∂P,
    P.real {y | v≤|(actual y-reference y)/w|})

/-- Original two bounds after averaging over the prescribed exact seed
law at a frozen environment. The mask failure enters only the scalar
bound, with coefficient one. -/
theorem physical_bridge_seed_average {n k : ℕ} (kn : k≤n) (r : Fin n → ℕ) (H : SimpleGraph {i // r i=1})
    [DecidableEq H.ConnectedComponent] (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d q c B J K₀ kH F G C c₇ c₈ t v : ℝ)
    (edge : d/n<1) (mask : ExactSeeds n k → Bool) (good : Bool) (valid : ∀ S,mask S=true → good=true)
    (gp : 0≤G) (cp : 0≤C) (vp : 0<v)
    (passed : ∀ S,mask S=true → paperPassingBridge r H S ord scan walk d q c B J K₀ kH F G C c₇ c₈ edge) :
    let ℓ := log n
    let β := 1/ℓ^2+ℓ^2/d^2
    let η := C*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+C*exp (-c₈*n/(d^4*ℓ^2))
    let σ := fixedSeedLaw kn
    let costs (S : ExactSeeds n k) := physicalBridgeCosts r H S ord scan walk d q c B J K₀ kH F t v edge (mask S) good
    (∫ S,(costs S).1 ∂σ)≤t^2*G*β+4*η ∧
      (∫ S,(costs S).2 ∂σ)≤G*β/v^2+η+σ.real {S | mask S=false} := by
  intro ℓ β η σ costs
  haveI : IsProbabilityMeasure σ := by dsimp only [σ,fixedSeedLaw]; infer_instance
  have bn : 0≤β := by dsimp only [β]; positivity
  have en : 0≤η := by dsimp only [η]; positivity
  let failed := {S | mask S=false}
  let tag := failed.indicator (fun _ => (1:ℝ))
  have bound (S : ExactSeeds n k) : (costs S).1≤t^2*G*β+4*η ∧ (costs S).2≤G*β/v^2+η+tag S := by
    cases m : mask S with
    | false =>
      have zero : (costs S).1=0 := by simp [costs,physicalBridgeCosts,m]
      have atMost : (costs S).2≤1 := measureReal_le_one
      have one : tag S=1 := Set.indicator_of_mem (s:=failed) m _
      rw [zero,one]
      exact ⟨by positivity,atMost.trans (le_add_of_nonneg_left (add_nonneg (div_nonneg (mul_nonneg gp bn) (sq_nonneg v)) en))⟩
    | true =>
      have g := valid S m
      have zero : tag S=0 := Set.indicator_of_not_mem (s:=failed) (by change ¬mask S=false; simp [m]) _
      rw [zero,add_zero]
      have h := passed S m
      simpa only [costs,physicalBridgeCosts,m,g,ite_true,if_true,decide_true] using And.intro (h.1 t) (h.2 v vp)
  have one := integral_mono (μ:=σ) (Integrable.of_finite (f:=fun S => (costs S).1)) (integrable_const _)
    (fun S => (bound S).1)
  have two := integral_mono (μ:=σ) (Integrable.of_finite (f:=fun S => (costs S).2))
    ((integrable_const _).add (Integrable.of_finite (f:=tag))) (fun S => (bound S).2)
  change (∫ S,(costs S).2 ∂σ)≤∫ S,(G*β/v^2+η)+tag S ∂σ at two
  rw [integral_add (integrable_const _) Integrable.of_finite] at two
  have price : (∫ S,tag S ∂σ)=σ.real failed := integral_indicator_one (Set.to_countable _).measurableSet
  simpa only [integral_const,measureReal_univ_eq_one,one_smul,price] using And.intro one two
end GTAll.Service
