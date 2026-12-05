import GTAll.QuenchedFullTapeTerminalDisagreement
import GTAll.ConditionalTerminalL2
import GTAll.QuenchedOriginalCutRelativeTolerance
import GTAll.QuenchedFrozenCutCenterMatching
import GTAll.QuenchedFrozenLateLimit
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Marks GTAll.Service GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
attribute [local instance 2000] wordProbabilityEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
noncomputable def printedTapeDisagreement {n : ℕ} (z : ReferenceInput n) (k : Fin (n+1)) (d q c B : ℝ)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (target : ℕ) : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let v := projectedCoefficients c d q ⟨n,z⟩
  let θ := selectedCenter v n d B
  let α := v.secondCount*(d/n)^2*retainedMass (1+d/n*v.susceptibility) (v.susceptibility/n*k.val) ((d/n)^2*v.third) θ.2
  let O := o r H
  fullTapeTerminalDisagreement r H k (fun _ => O.delays) O.initialOrder O.outsideScan O.componentOrder ⌊B*n/d^4⌋₊ ⌊θ.2⌋₊
    (μ.real {true}) measureReal_le_one (α/sqrt (n/(q*d^3))) ((k.val-θ.1)/sqrt (n/(q*d^3))) target

noncomputable def printedTapeTest {n : ℕ} (z : ReferenceInput n) (k : Fin (n+1)) (d q c B : ℝ)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (A : Set ℝ) : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let v := projectedCoefficients c d q ⟨n,z⟩
  let θ := selectedCenter v n d B
  let α := v.secondCount*(d/n)^2*retainedMass (1+d/n*v.susceptibility) (v.susceptibility/n*k.val) ((d/n)^2*v.third) θ.2
  let O := o r H
  fullTapeReferenceEvent r H k (fun _ => O.delays) O.initialOrder O.outsideScan O.componentOrder ⌊B*n/d^4⌋₊ ⌊θ.2⌋₊
    (μ.real {true}) measureReal_le_one (α/sqrt (n/(q*d^3))) A

noncomputable def printedTapeTolerance {n : ℕ} (z : ReferenceInput n) (k : Fin (n+1)) (d q B : ℝ)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H) : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let m := if hp : d/n<1 then frozenQueueStatistic r H (o r H) ⌊B*n/d^4⌋₊ k.val
    (Nat.le_of_lt_succ k.isLt) (sqrt (n/(q*d^3))) (d/n) hp else 0
  max (sqrt m) (1/d)

noncomputable def printedTapeTail {n : ℕ} (z : ReferenceInput n) (k : Fin (n+1)) (d q B : ℝ)
    (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H) : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let f := ⌊B*n/d^4⌋₊
  let O := o r H
  let w := sqrt (n/(q*d^3))
  if hp : d/n<1 then
    let D := randomEdges (univ.filter (fun j => 2≤r j))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let law := Measure.pi (fun _ : ↥D ⊕ I => coin (d/n) hp.le)
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    (σ.prod law).real {p | printedTapeTolerance z k d q B o*w<earlyGraphSupremum r H p.1 O.delays O.initialOrder O.outsideScan O.componentOrder f k.val (d/n) p.2}
  else 0

noncomputable def printedTapeMiddle {n : ℕ} (z : ReferenceInput n) (k : Fin (n+1)) (d L κ : ℝ)
    (μ : Measure Bool) [IsProbabilityMeasure μ] : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let D := randomEdges (univ.filter (fun j => 2≤r j))
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  (σ.prod (Measure.pi (fun _ : ↥D => μ))).real {p |
    (closure (graphFromObservation r H p.2) r p.1).card∈Set.Ico ⌊L*n/d^3⌋₊ ⌈κ*n⌉₊}

end GTAll.ERCenter
