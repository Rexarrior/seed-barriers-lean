import GTAll.QuenchedUnlimitedClockMeasurability
import GTAll.QuenchedFullTapeTerminalDisagreement
namespace GTAll.Service
open Finset Set MeasureTheory Real GTAll.Quenched GTAll.Marks GTAll.ERCenter GTAll.Clocks GTAll.Revealment GTAll.Path
open Classical
open scoped symmDiff
attribute [local instance 2000] wordProbabilityEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
set_option maxHeartbeats 1300000

/-- The normalized completed scalar on the actual unrestricted terminal
trial. Only its private padding comes from extra bits. -/
noncomputable def unrestrictedReferenceScalar {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (p a : ℝ)
    (x : Bits (↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n))))
    (ω : Fin n → ℝ) : ℝ :=
  let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let st := initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)
  a*((ordinaryMass (fun i => (members M i).card) st.seen f (wordColumns M (earlyGraphWord r H S ω ord scan walk f x)) h:ℝ)
    -expectedMass M st.seen p h)

theorem unrestricted_reference_scalar_clock_measurable {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (p a : ℝ)
    (x : Bits (↥(randomEdges (univ.filter (fun v => 2≤r v))) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)))) :
    Measurable (unrestrictedReferenceScalar r H S ord scan walk f h p a x) := by
  let M := graphModel r H S (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let order := graphInitial r H S (labelOrder ord)
  let st := initial order (∅ : Finset H.ConnectedComponent)
  let I := randomEdges M.slow
  let b := liftFree I (fun i => x (.inl i))
  exact unrestricted_completed_column_measurable M rfl (fun i (ω : Fin n → ℝ) => ω i) (fun i => measurable_pi_apply i)
    order b f (fun i => x (.inr i)) (fun U => a*((ordinaryMass (fun i => (members M i).card) st.seen f U h:ℝ)-expectedMass M st.seen p h))

theorem terminal_disagreement_uses_unrestricted_scalar {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (k : Fin (n+1)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (p a cut : ℝ) (p1 : p≤1)
    (target : ℕ) (ω : Fin n → ℝ) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let J := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ J => coin p p1)
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let hit := {z : Finset (Fin n) × Bits (↥D⊕J) | target≤(closure (graphFromObservation r H (fun i => z.2 (.inl i))) r z.1).card}
    let sign := {z : Finset (Fin n) × Bits (↥D⊕J) | -cut<unrestrictedReferenceScalar r H z.1 ord scan walk f h p a z.2 ω}
    fullTapeTerminalDisagreement r H k (fun _ => ω) ord scan walk f h p p1 a cut target=(σ.prod P).real (hit ∆ sign) := by
  rfl

theorem unrestricted_scalar_has_reference_test {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (k : Fin (n+1)) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (p a : ℝ) (p1 : p≤1)
    (ω : Fin n → ℝ) (A : Set ℝ) :
    let D := randomEdges (univ.filter (fun v => 2≤r v))
    let J := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ J => coin p p1)
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    fullTapeReferenceEvent r H k (fun _ => ω) ord scan walk f h p p1 a A=
      (σ.prod P).real {z | unrestrictedReferenceScalar r H z.1 ord scan walk f h p a z.2 ω∈A} := by
  rfl
end GTAll.Service
