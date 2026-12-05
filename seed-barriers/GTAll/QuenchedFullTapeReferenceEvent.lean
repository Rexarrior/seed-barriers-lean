import GTAll.QuenchedExactReferenceSeedMixture
namespace GTAll.Quenched
open Finset Set MeasureTheory GTAll.Marks GTAll.Service GTAll.ERCenter GTAll.SeedCoupling GTAll.Revealment GTAll.Clocks
open Classical
attribute [local instance 2000] wordProbabilityEq

/-- A Borel test of the actual completed word and the uniform fixed-size
seed, sampled jointly on its full physical horizon. -/
noncomputable def fullTapeReferenceEvent {n : ℕ} [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent] (k : Fin (n+1))
    (delay : Finset (Fin n) → Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ)
    (p : ℝ) (p1 : p≤1) (α : ℝ) (A : Set ℝ) : ℝ :=
  let I := randomEdges (univ.filter (fun v => 2≤r v))
  let U := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥I ⊕ U => coin p p1)
  let M (S : Finset (Fin n)) := graphModel r H S (delay S) (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let seen S := (initial (graphInitial r H S (labelOrder ord)) (∅ : Finset H.ConnectedComponent)).seen
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  (σ.prod P).real {z | α*((ordinaryMass (fun u => (members (M z.1) u).card) (seen z.1) f
      (wordColumns (M z.1) (earlyGraphWord r H z.1 (delay z.1) ord scan walk f z.2)) h:ℝ)
      -expectedMass (M z.1) (seen z.1) p h)∈A}

theorem full_tape_reference_event_mixture {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) [DecidableEq H.ConnectedComponent] (k : Fin (n+1))
    (delay : Finset (Fin n) → Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f h : ℕ) (hf : h≤f)
    {p : ℝ} (hp : 0<p) (p1 : p<1) (α : ℝ) (A : Set ℝ) (ma : MeasurableSet A) :
    let seed (π : Equiv.Perm (Fin n)) := imageSet (prefixTemplate k) π
    let law (π : Equiv.Perm (Fin n)) := wordReferenceLaw r H (seed π) (delay (seed π)) ord scan walk h h p p1.le α
    fullTapeReferenceEvent r H k delay ord scan walk f h p p1.le α A=
      (orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure law : Measure ℝ).real A :=
  frozen_seed_reference_equals_order_mixture r H k delay ord scan walk f h h hf le_rfl hp p1 α A ma
end GTAll.Quenched
