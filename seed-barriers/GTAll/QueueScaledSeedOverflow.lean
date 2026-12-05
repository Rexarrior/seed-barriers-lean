import GTAll.QueueOriginalSeedOverflow
import GTAll.QueueCutoffScales
import GTAll.DeadlineSeedBudget
import GTAll.QueueFlatSeedOverflow

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) scaledOverflowVertexEq : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance queueScaledSeedOverflowSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueScaledSeedOverflowDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- With the original ceiling cutoff, the single overflow on the actual seed, edge and completed array law has cost at most 17 B² d⁵/n. -/
theorem original_seed_rank_overflow_at_scale (k : ℕ) (hk : k≤n) (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f : ℕ) {d B : ℝ} (np : 0<(n:ℝ)) (d1 : 1≤d) (Bpos : 0≤B) (edge : d/n<1) :
    let p := d/n
    let p1 := edge
    let μ := coin p p1.le
    let M (S : Finset (Fin n)) := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
    let D := randomEdges (M ∅).slow
    let P := Measure.pi (fun _ : ↥D ⊕ I => μ)
    let σ := seeds k (by simpa only [Fintype.card_fin] using hk)
    let w (S : Finset (Fin n)) (x : (↥D ⊕ I) → Bool) :=
      physicalWord (M S) (liftFree D (fun e => x (.inl e))) f (Fintype.card (Fin n))
        (initial (graphInitial r H S (labelOrder ord)) ∅) (fun i => x (.inr i))
    let z (c : H.ConnectedComponent) := (members (M ∅) c).card
    let γ : ℝ := k/n
    let s₂ := ∑ c,(z c:ℝ)^2
    let s₃ := ∑ c,(z c:ℝ)^3
    let seeded (S : Finset (Fin n)) := univ.filter (fun c => S∈seedHit (members (M ∅) c))
    let R := ⌈(B+2*B^2+2)*(n/d^3)⌉₊
    s₂≤B*n → s₃≤B*n*d^2 → γ≤B/d^4 → (f:ℝ)≤B*n/d^4 →
    (σ.prod P).real {x | (R:ℝ)<(f:ℝ)+(ordinaryMass z (seeded x.1) f (wordColumns (M ∅) (w x.1 x.2)) f:ℝ)}≤
      17*B^2*(d^5/n) := by
  let M := graphModel r H ∅ delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let z (c : H.ConnectedComponent) := (members M c).card
  let s₂ := ∑ c,(z c:ℝ)^2
  let s₃ := ∑ c,(z c:ℝ)^3
  let t : ℝ := n/d^3
  let R := ⌈(B+2*B^2+2)*t⌉₊
  have dp := zero_lt_one.trans_le d1
  have tp : 0<t := div_pos np (pow_pos dp _)
  dsimp only
  intro two three budget rank
  have bounds := rank_overflow_scales (γ:=(k:ℝ)/n) (h:=(f:ℝ)) np d1 Bpos
    (by positivity) (Nat.cast_nonneg f) (show 0≤s₂ from sum_nonneg (fun _ _ => sq_nonneg _))
    (show 0≤s₃ from sum_nonneg (fun _ _ => by positivity)) two three budget rank
  have margin := bounds.1.trans (Nat.le_ceil ((B+2*B^2+2)*t))
  exact (original_seed_rank_overflow (R:=(R:ℝ)) k hk r H delay ord scan walk f (div_pos dp np) edge tp margin).trans bounds.2

end GTAll.Service
