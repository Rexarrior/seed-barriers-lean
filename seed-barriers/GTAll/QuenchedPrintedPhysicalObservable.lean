import GTAll.QuenchedActualFrozenPhaseIdentity
import GTAll.QuenchedSharedGraphDisintegration
import GTAll.QuenchedPhysicalSeedKernel
import GTAll.QuenchedPrefixObservation
namespace GTAll.Service
open Finset Set MeasureTheory Real GTAll.Quenched GTAll.Clocks GTAll.Revealment GTAll.Energy GTAll.ERCenter GTAll.Marks
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] errorSeedSpace errorSeedDiscrete fourierExactMeas fourierExactDisc
attribute [local irreducible] originalField selectedCenter projectedCoefficients
set_option maxHeartbeats 1700000

/-- The scalar physical observable divided by the printed window width. This
uses the actual graph bits shared by all seeds and the same numerical clocks. -/
noncomputable def printedPhysicalScalar {n : ℕ} (k : ℕ) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F : ℝ)
    (b : Bits ↥(randomEdges (univ.filter (fun i => 2≤r i)))) (ω : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  let base (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order (S : Finset (Fin n)) := graphInitial r H S (labelOrder ord)
  let p := d/n
  let S₂ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^2
  let S₃ := ∑ j : H.ConnectedComponent,((members (base ∅) j).card:ℝ)^3
  let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
  let ρ (a h : ℝ) := retainedMass (1+p*S₂) (S₂/n*a) (p^2*S₃) h
  let ψ (i : ℕ) := kH*(base ∅).slow.card/n+M₂*p^2*(ρ kH i)^2/2-i
  let ℓ := log n
  let Δ := B*n/d^4/ℓ^2
  let τ := ∑ i∈range ⌊F-J*Δ⌋₊,(ψ i)⁻¹
  let cap := ⌊(1-4/ℓ^2)*min (ρ kH F) (c*n/(q*d^3))⌋₊
  let K := ⌈K₀*n/(q*d^4)⌉₊
  let M (S : Finset (Fin n)) := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) cap K (some τ)
  let I := randomEdges (univ.filter (fun v => 2≤r v))
  let α := M₂*p^2*ρ k F
  let w := sqrt (n/(q*d^3))
  if manuscriptDeadlineMask (base S) (order S) c d q B C_A a₀ C₀ C_m kH then
    originalField (withDelay (M S) ω) (order S) (liftFree I b) τ p α / w else 0

theorem printed_physical_scalar_measurable {n : ℕ} (k : ℕ) (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m kH F : ℝ)
    (b : Bits ↥(randomEdges (univ.filter (fun i => 2≤r i)))) (S : Finset (Fin n)) :
    Measurable (fun ω => printedPhysicalScalar k r H ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F b ω S) := by
  unfold printedPhysicalScalar
  dsimp only
  split
  · exact (measurable_field _ (fun v (ω : Fin n → ℝ) => ω v) (fun v => measurable_pi_apply v) _ _ _ _ _).div_const _
  · exact measurable_const

attribute [local irreducible] printedPhysicalScalar

private theorem measurable_marked_clock {E Ω S : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable E] [MeasurableSingletonClass E] [Countable S] [MeasurableSingletonClass S]
    (Y : (E×Ω)×S → ℝ) (h : ∀ e s,Measurable (fun ω => Y ((e,ω),s))) : Measurable Y := by
  apply measurable_from_prod_countable
  intro s
  exact (measurable_from_prod_countable (f:=fun z : Ω×E => Y ((z.2,z.1),s)) (fun e => h e s)).comp measurable_swap

/-- The phase root used by the terminal criterion is an honest observable of
the original G(n,p), thresholds, clocks and private seed set. -/
noncomputable def originalPrintedScalar {n : ℕ} (k : ℕ) (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m : ℝ)
    (y : (ReferenceInput n × (Fin n → ℝ)) × Finset (Fin n)) : ℝ :=
  let r := y.1.1.1
  let H := (graph y.1.1.2).induce {v | r v=1}
  let θ := selectedCenter (projectedCoefficients c d q ⟨n,y.1.1⟩) n d B
  printedPhysicalScalar k r H ord scan (walk r H) d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2
    (fun i => y.1.1.2 (.inl i.val)) y.1.2 y.2

theorem original_printed_scalar_measurable {n : ℕ} (k : ℕ) (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m : ℝ) :
    Measurable (originalPrintedScalar k ord scan walk d q c B J K₀ C_A a₀ C₀ C_m) := by
  apply measurable_marked_clock
  intro z S
  unfold originalPrintedScalar
  dsimp only
  apply printed_physical_scalar_measurable
end GTAll.Service
