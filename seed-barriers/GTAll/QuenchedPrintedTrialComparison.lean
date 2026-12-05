import GTAll.QuenchedUnrestrictedReferenceScalar
import GTAll.QuenchedTerminalScalarStrip
import GTAll.QuenchedPrintedPhysicalObservable
import GTAll.QuenchedPrintedTapeData
import GTAll.QuenchedClockSeedTailFubini
namespace GTAll.Service
open Finset Set MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Energy GTAll.Clocks GTAll.Revealment GTAll.Path
open Classical
open scoped symmDiff
attribute [local instance 2000] wordProbabilityEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
attribute [local irreducible] printedPhysicalScalar unrestrictedReferenceScalar closure graphFromObservation
set_option maxHeartbeats 1700000

/-- Explicit finite comparison on the original conditional graph with one
private seed and one shared clock vector. Only the reference depends on the
filler; the physical event on the left uses just the original edge bits. -/
theorem original_frozen_trial_comparison {n : ℕ} (e : ReferenceInput n) (k : Fin (n+1))
    (μ : Measure Bool) [IsProbabilityMeasure μ] (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m u x : ℝ) (target : ℕ) (ω : Fin n → ℝ) :
    let r := e.1
    let H := (graph e.2).induce {i | r i=1}
    let v := projectedCoefficients c d q ⟨n,e⟩
    let θ := selectedCenter v n d B
    let w := sqrt (n/(q*d^3))
    let p := μ.real {true}
    let a := v.secondCount*(d/n)^2*retainedMass (1+d/n*v.susceptibility) (v.susceptibility/n*k.val) ((d/n)^2*v.third) θ.2/w
    let z := ((k.val:ℝ)-θ.1)/w
    let f := ⌊B*n/d^4⌋₊
    let D := randomEdges (univ.filter (fun i => 2≤r i))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let Q := Measure.pi (fun _ : ↥D => coin p measureReal_le_one)
    let P := Measure.pi (fun _ : ↥D⊕I => coin p measureReal_le_one)
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let hit := {y : Finset (Fin n) × Bits ↥D | target≤(closure (graphFromObservation r H y.2) r y.1).card}
    let X (y : Finset (Fin n) × Bits ↥D) := printedPhysicalScalar k.val r H ord scan (walk r H) d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 y.2 ω y.1
    let get (y : Finset (Fin n) × Bits (↥D⊕I)) := (y.1,fun i : ↥D => y.2 (.inl i))
    let ref (y : Finset (Fin n) × Bits (↥D⊕I)) := unrestrictedReferenceScalar r H y.1 ord scan (walk r H) f ⌊θ.2⌋₊ p a y.2 ω
    let o (r : Fin n → ℕ) (G : SimpleGraph (Ordinary r)) : EarlyServiceOrders r G := ⟨ω,ord,scan,walk r G⟩
    (σ.prod Q).real (hit ∆ {y | -x<X y})≤
      printedTapeDisagreement e k d q c B o μ target+
      (σ.prod P).real {y | u≤|X (get y)-ref y|}+
      printedTapeTest e k d q c B o μ {a | |z+a|≤|z-x|+u} := by
  intro r H v θ w p a z f D I Q P σ hit X get ref o
  let Y := {y | -x<X y}
  haveI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  have project := exact_seed_filler_event (U:=I) σ (coin p measureReal_le_one) (hit ∆ Y)
  have bound := terminal_scalar_disagreement_strip (σ.prod P) (get ⁻¹' hit) ref (fun y => X (get y)) z x u
  have terminal := terminal_disagreement_uses_unrestricted_scalar r H k ord scan (walk r H) f ⌊θ.2⌋₊ p a z measureReal_le_one target ω
  have strip := unrestricted_scalar_has_reference_test r H k ord scan (walk r H) f ⌊θ.2⌋₊ p a measureReal_le_one ω {s | |z+s|≤|z-x|+u}
  rw [←project]
  change (σ.prod P).real ((get ⁻¹' hit) ∆ {y | -x<X (get y)})≤_
  refine bound.trans_eq ?_
  exact congrArg₂ (·+·) (congrArg₂ (·+·) terminal.symm rfl) strip.symm
end GTAll.Service
