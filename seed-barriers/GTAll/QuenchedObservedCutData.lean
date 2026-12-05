import GTAll.QuenchedFullTapeReferenceEvent
import GTAll.ConditionalTerminalL2
import GTAll.QuenchedOriginalCutRelativeTolerance
import GTAll.QuenchedFrozenCutCenterMatching
import GTAll.QuenchedFrozenLateLimit
namespace GTAll.ERCenter
open Finset Set Filter Topology Real MeasureTheory GTAll.Marks GTAll.Service GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
attribute [local instance 2000] wordProbabilityEq
attribute [local instance] errorSeedSpace errorSeedDiscrete
noncomputable def cutOrders {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r)) : EarlyServiceOrders r H :=
  ⟨fun _ => 0,1,1,fun _ _ => 1⟩

noncomputable def observedCutBudget {n : ℕ} (o : PrefixObservation n) (c d q B y : ℝ) : Fin (n+1) :=
  ⟨min ⌊prefixObservedCenter c d q B o+y*sqrt (n/(q*d^3))⌋₊ n,Nat.lt_succ_of_le (min_le_right _ _)⟩

noncomputable def cutCoordinate {n : ℕ} (z : ReferenceInput n) (c d q B y : ℝ) : ℝ :=
  ((observedCutBudget (prefixObservation z) c d q B y).val-prefixObservedCenter c d q B (prefixObservation z))/sqrt (n/(q*d^3))

noncomputable def observedCutTest {n : ℕ} (z : ReferenceInput n) (c d q B y : ℝ)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (A : Set ℝ) : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let k := observedCutBudget (prefixObservation z) c d q B y
  let v := projectedCoefficients c d q ⟨n,z⟩
  let θ := selectedCenter v n d B
  let α := v.secondCount*(d/n)^2*retainedMass (1+d/n*v.susceptibility) (v.susceptibility/n*k.val) ((d/n)^2*v.third) θ.2
  fullTapeReferenceEvent r H k (fun _ _ => 0) 1 1 (fun _ _ => 1) ⌊B*n/d^4⌋₊ ⌊θ.2⌋₊
    (μ.real {true}) measureReal_le_one (α/sqrt (n/(q*d^3))) A

noncomputable def observedCutTolerance {n : ℕ} (z : ReferenceInput n) (c d q B y : ℝ) : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let k := observedCutBudget (prefixObservation z) c d q B y
  let m := if hp : d/n<1 then frozenQueueStatistic r H (cutOrders r H) ⌊B*n/d^4⌋₊ k.val
    (Nat.le_of_lt_succ k.isLt) (sqrt (n/(q*d^3))) (d/n) hp else 0
  max (sqrt m) (1/d)

noncomputable def observedCutTail {n : ℕ} (z : ReferenceInput n) (c d q B y : ℝ) : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let k := observedCutBudget (prefixObservation z) c d q B y
  let f := ⌊B*n/d^4⌋₊
  let O := cutOrders r H
  let w := sqrt (n/(q*d^3))
  if hp : d/n<1 then
    let D := randomEdges (univ.filter (fun j => 2≤r j))
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let law := Measure.pi (fun _ : ↥D ⊕ I => coin (d/n) hp.le)
    let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    (σ.prod law).real {p | observedCutTolerance z c d q B y*w<earlyGraphSupremum r H p.1 O.delays O.initialOrder O.outsideScan O.componentOrder f k.val (d/n) p.2}
  else 0

noncomputable def observedCutMiddle {n : ℕ} (z : ReferenceInput n) (c d q B y L κ : ℝ)
    (μ : Measure Bool) [IsProbabilityMeasure μ] : ℝ :=
  let r := z.1
  let H := (graph z.2).induce {j | r j=1}
  let k := observedCutBudget (prefixObservation z) c d q B y
  let D := randomEdges (univ.filter (fun j => 2≤r j))
  let σ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
  (σ.prod (Measure.pi (fun _ : ↥D => μ))).real {p |
    (closure (graphFromObservation r H p.2) r p.1).card∈Set.Ico ⌊L*n/d^3⌋₊ ⌈κ*n⌉₊}

end GTAll.ERCenter
