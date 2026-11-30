import GTAll.QuenchedUnrestrictedSeedTail
import GTAll.QuenchedClockSeedTailFubini
import GTAll.ReferenceProjectedInputs
namespace GTAll.Service
open Finset Set MeasureTheory Real GTAll.Quenched GTAll.Clocks GTAll.Marks GTAll.ERCenter GTAll.Revealment
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
attribute [local irreducible] printedPhysicalScalar unrestrictedReferenceScalar selectedCenter projectedCoefficients retainedMass
set_option maxHeartbeats 1800000

/-- The middle price in the physical one-trial comparison conditional on an
arbitrary numerical clock vector. -/
noncomputable def projectedClockScalarTail {n : ℕ} (e : ReferenceInput n) (k : Fin (n+1))
    (μ : Measure Bool) [IsProbabilityMeasure μ] (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m u : ℝ) (ω : Fin n → ℝ) : ℝ :=
  let r := e.1
  let H := (graph e.2).induce {i | r i=1}
  let v := projectedCoefficients c d q ⟨n,e⟩
  let θ := selectedCenter v n d B
  let w := sqrt (n/(q*d^3))
  let p := μ.real {true}
  let a := v.secondCount*(d/n)^2*retainedMass (1+d/n*v.susceptibility) (v.susceptibility/n*k.val) ((d/n)^2*v.third) θ.2/w
  let f := ⌊B*n/d^4⌋₊
  let D := randomEdges (univ.filter (fun i => 2≤r i))
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D⊕I => coin p measureReal_le_one)
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  let X (y : Finset (Fin n) × Bits (↥D⊕I)) := printedPhysicalScalar k.val r H ord scan (walk r H) d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 (fun i => y.2 (.inl i)) ω y.1
  let Z (y : Finset (Fin n) × Bits (↥D⊕I)) := unrestrictedReferenceScalar r H y.1 ord scan (walk r H) f ⌊θ.2⌋₊ p a y.2 ω
  (σ.prod P).real {y | u≤|X y-Z y|}

/-- Exact exchange between the true shared clocks in the sign comparison and
the unrestricted scalar tail on the original joint graph-clock space. -/
theorem projected_clock_tail_disintegration {n : ℕ} (e : ReferenceInput n) (k : Fin (n+1))
    (μ : Measure Bool) [IsProbabilityMeasure μ] (ord scan : Equiv.Perm (Fin n))
    (walk : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (d q c B J K₀ C_A a₀ C₀ C_m u : ℝ) :
    let H := (graph e.2).induce {i | e.1 i=1}
    let v := projectedCoefficients c d q ⟨n,e⟩
    let θ := selectedCenter v n d B
    let T := projectedClockScalarTail e k μ ord scan walk d q c B J K₀ C_A a₀ C₀ C_m u
    Measurable T ∧ (∀ ω,T ω ∈ Icc (0:ℝ) 1) ∧
      ∀ (hp : d/n<1),μ.real {true}=d/n → v=empiricalCoefficients ⟨n,e⟩ →
      (∫ ω,T ω ∂clockProduct n)=∫ S : ExactSeeds n k.val,unrestrictedSeedTail e.1 H S ord scan (walk e.1 H)
        d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 u hp ∂fixedSeedLaw (Nat.le_of_lt_succ k.isLt) := by
  intro H v θ T
  let p := μ.real {true}
  let f := ⌊B*n/d^4⌋₊
  let a := v.secondCount*(d/n)^2*retainedMass (1+d/n*v.susceptibility) (v.susceptibility/n*k.val) ((d/n)^2*v.third) θ.2/sqrt (n/(q*d^3))
  let D := randomEdges (univ.filter (fun i => 2≤e.1 i))
  let U := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D⊕U => coin p measureReal_le_one)
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  letI : IsProbabilityMeasure σ := by dsimp only [σ]; infer_instance
  let X (b : Bits (↥D⊕U)) := printedPhysicalScalar k.val e.1 H ord scan (walk e.1 H) d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 (fun i => b (.inl i)) 
  let Z (S : Finset (Fin n)) (b : Bits (↥D⊕U)) := unrestrictedReferenceScalar e.1 H S ord scan (walk e.1 H) f ⌊θ.2⌋₊ p a b
  let A S b (ω : Fin n → ℝ) := u≤|X b ω S-Z S b ω|
  have am S b : MeasurableSet {ω | A S b ω} := measurableSet_le measurable_const
    (((printed_physical_scalar_measurable k.val e.1 H ord scan (walk e.1 H) d q c B J K₀ C_A a₀ C₀ C_m θ.1 θ.2 (fun i => b (.inl i)) S).sub
      (unrestricted_reference_scalar_clock_measurable e.1 H S ord scan (walk e.1 H) f ⌊θ.2⌋₊ p a b)).abs)
  have fin := clock_seed_tape_event_fubini σ P (clockProduct n) A am
  refine ⟨fin.1,fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩,?_⟩
  intro hp atom ok
  refine fin.2.trans ?_
  have kn := Nat.le_of_lt_succ k.isLt
  have seedlaw : σ=(fixedSeedLaw kn).map (fun S : ExactSeeds n k.val => S.val) := (actual_private_seed_measure kn).symm
  rw [seedlaw,integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall (fun S => ?_)
  have h₂ := congrArg ReferenceCoefficients.secondCount ok
  have hS := congrArg ReferenceCoefficients.susceptibility ok
  have h₃ := congrArg ReferenceCoefficients.third ok
  dsimp only [A,X,Z,a,unrestrictedSeedTail,P,p,f]
  simp only [h₂,hS,h₃,atom,empiricalCoefficients,empiricalAtom,empiricalPower,H]
  rfl
end GTAll.Service
