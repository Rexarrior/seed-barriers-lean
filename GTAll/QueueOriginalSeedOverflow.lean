import GTAll.QueueOriginalSeedWord
import GTAll.DeadlineSeedBudget
import GTAll.QueueFlatSeedOverflow

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Clocks GTAll.Revealment
open Classical
variable {n : ℕ}
local instance (priority := 2000) seedOverflowVertexEq : DecidableEq (Fin n) := (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance queueOriginalSeedOverflowSpace : MeasurableSpace (Finset (Fin n)) := ⊤
local instance queueOriginalSeedOverflowDiscrete : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- On the original fixed graph and frozen numerical clocks, charge exactly
one overflow of the terminal total rank under the joint law of the exact
seed set, original unrevealed edge bits, and independent completion cells. -/
theorem original_seed_rank_overflow (k : ℕ) (hk : k≤n) (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (delay : Fin n → ℝ) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (f : ℕ) {p t R : ℝ} (hp : 0<p) (p1 : p<1) (tp : 0<t) :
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
    f+(γ+p*f)*s₂+2*t≤R →
    (σ.prod P).real {x | R<(f:ℝ)+(ordinaryMass z (seeded x.1) f (wordColumns (M ∅) (w x.1 x.2)) f:ℝ)}≤
      (γ+16*p*f)*s₃/t^2 := by
  let μ := coin p p1.le
  let M (S : Finset (Fin n)) := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
  let D := randomEdges (M ∅).slow
  let I := PhysicalCell (Fin n) f (Fintype.card (Fin n))
  let P := Measure.pi (fun _ : ↥D ⊕ I => μ)
  let Q := Measure.pi (fun _ : I => μ)
  let σ := seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using hk)
  let z (c : H.ConnectedComponent) := (members (M ∅) c).card
  let seeded (S : Finset (Fin n)) := univ.filter (fun c => S∈seedHit (members (M ∅) c))
  let E := {x : Finset (Fin n) × (I → Bool) | R<(f:ℝ)+(ordinaryMass z (seeded x.1) f (wordColumns (M ∅) x.2) f:ℝ)}
  let F (x : Finset (Fin n) × ((↥D ⊕ I) → Bool)) := (x.1,
    physicalWord (M x.1) (liftFree D (fun e => x.2 (.inl e))) f (Fintype.card (Fin n))
      (initial (graphInitial r H x.1 (labelOrder ord)) ∅) (fun i => x.2 (.inr i)))
  have law : (σ.prod P).map F=σ.prod Q := original_seed_physical_word k hk r H delay ord scan walk f μ
  dsimp only
  intro margin
  change (σ.prod P).real (F ⁻¹' E)≤_
  rw [←map_measureReal_apply (measurable_of_countable F) MeasurableSet.of_discrete,law]
  have pay := flat_word_seed_overflow (R:=R) (M ∅) k (by simpa only [Fintype.card_fin] using hk) f hp p1 tp
  simp only [Fintype.card_fin] at pay
  exact pay margin

end GTAll.Service
