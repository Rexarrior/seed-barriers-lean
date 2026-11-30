import GTAll.QueueGraphSamplePrice
import GTAll.QueueGraphOverflowPrice
import GTAll.QueueOutsidePrices
import GTAll.QueueAverageSeedCosts

namespace GTAll.Service
open Finset MeasureTheory Real GTAll.Quenched GTAll.Path GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) queueMeanPriceVertexEq : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance queueMeanPriceSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueMeanPriceDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] ordinaryPower ordinaryBlock earlyGraphSupremum earlyGraphRank

/-- The conditional expectation of the entire original early supremum at
one fixed environment and numerical duration vector. All seed and rank
costs are paid. Only the original seed-averaged profile depends on H. -/
theorem original_graph_mean_queue_price (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f k : ℕ) (hk : k≤n)
    {B d w : ℝ} (np : 0<(n:ℝ)) (d1 : 1≤d) (bn : 0≤B) (wp : 0<w) (edge : d/n<1)
    (two : ordinaryPower H 2≤B*n) (three : ordinaryPower H 3≤B*n*d^2)
    (rows : (f:ℝ)≤B*n/d^4) (budget : (k:ℝ)≤B*n/d^4) :
    let L := univ.filter (fun v => 2≤r v)
    let D := randomEdges L
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let P := Measure.pi (fun _ : ↥D ⊕ I => coin (d/n) edge.le)
    let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
    let C₁ := B+2*B^2+2
    let R := ⌈C₁*(n/d^3)⌉₊
    let A := C₁+1
    let D₀ := A+B+3*B^2+B^3
    let Δ := (2*A+D₀)/2
    let m := ∫ S,running (profileError (ordinaryBlock r H) (d/n) ((k:ℝ)/n) S) f ∂σ
    R≤n → (R:ℝ)≤A*n/d^3 → (Lᶜ.card:ℝ)≤B*n/d →
    (∫ z,min 1 (earlyGraphSupremum r H z.1 delay ord scan walk f k (d/n) z.2/w) ∂σ.prod P)≤
      17*B^2*(d^5/n)+(B*sqrt n/d^2+
        (4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d)+(Δ/d)*m)/w := by
  let L := univ.filter (fun v => 2≤r v)
  let D := randomEdges L
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D ⊕ I => coin (d/n) edge.le)
  let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
  let C₁ := B+2*B^2+2
  let R := ⌈C₁*(n/d^3)⌉₊
  let A := C₁+1
  let D₀ := A+B+3*B^2+B^3
  let Δ := (2*A+D₀)/2
  let a := 4*A*sqrt n/d^2+(4*A^3/3+B*A^2/2)*(n/d^6)+A/2+8*B^2*d
  let bad := {z : Finset (Fin n) × ((↥D ⊕ I) → Bool) | R<earlyGraphRank r H z.1 delay ord scan walk f z.2}
  let X S x := min 1 (earlyGraphSupremum r H S delay ord scan walk f k (d/n) x/w)
  let seed (S : Finset (Fin n)) := |((L∩S).card:ℝ)-k*L.card/n|
  let profile S := running (profileError (ordinaryBlock r H) (d/n) ((k:ℝ)/n) S) f
  have an : 0≤A := by dsimp only [A,C₁]; positivity
  have bpos : 0≤Δ/d := by dsimp only [Δ,D₀]; positivity
  dsimp only
  intro room rank ordinary
  have frozen : ∀ᵐ S ∂σ,(∫ x,X S x ∂P)≤P.real {x | (S,x)∈bad}+(seed S+a+(Δ/d)*profile S)/w := by
    filter_upwards [GTAll.ClockMargins.seeds_card_ae (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)] with S size
    exact original_graph_sample_price r H S delay ord scan walk f R k size np d1 wp an bn edge room two three rank rows budget
  have out := original_outside_seed_price k hk L np d1 bn budget
  have dec : instDecidableEqFin n = queueMeanPriceVertexEq (n:=n) := Subsingleton.elim _ _
  rw [dec] at out
  have outPaid := out ordinary
  have tail := original_graph_overflow_price r H delay ord scan walk f k hk np d1 bn edge two three rows budget
  exact average_frozen_queue_costs σ P bad X seed profile wp bpos frozen outPaid le_rfl tail

end GTAll.Service
