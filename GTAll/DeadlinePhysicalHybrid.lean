import GTAll.DeadlinePhysicalComponentTape
import GTAll.DeadlinePhysicalMarkTape

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Pathwise hybrid representation of the original physical scheduler.
One pair of completed arrays serves all checkpoints simultaneously, with
the original order and both caps fixed at their model values. The
integer queue is identified only at attained ranks. -/
theorem physical_hybrid_at_checkpoints (M : Model V C) (g : Geometry M)
    (partition : ∀ v,M.component v=none → v∈M.slow) (pos : ∀ v∈M.slow,0<M.threshold v)
    (order : List (C × V)) (unique : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (f : ℕ)
    (uPad : ℕ → V → Bool) (jPad : V → Event V → Bool)
    (uAfter : Fin f → V → Bool) (jAfter : V → Fin (Fintype.card V) → Bool) :
    let init := initial order ∅
    let qs (k : ℕ) := bundles M ∅ ∅ b k init
    let state (k : ℕ) := (qs k).foldl (appendBundle M) init
    let z (c : C) := (members M c).card
    let U := physicalUTape M f (physicalUColumns M b uPad f init) uAfter
    let J := physicalJTape M b (state f).history jPad jAfter
    ∀ k≤f, let h := (qs k).length
      (state k).services=h ∧
      (state k).history.length=h+ordinaryMass z init.seen f U h ∧
      hybridQueue M.slow M.seed M.threshold z init.seen (Fintype.card V) f U J h=
        ((waitingSet M ∅ b (state k)).card:ℤ) := by
  let init := initial order (∅ : Finset C)
  let qs (k : ℕ) := bundles M ∅ ∅ b k init
  let state (k : ℕ) := (qs k).foldl (appendBundle M) init
  dsimp only
  intro k le
  have ranks : (state k).services=(qs k).length := by
    change ((qs k).foldl (appendBundle M) init).services=_
    rw [final_service_count]; simp [init,initial]
  have mass := actual_mass_from_full_U M g partition order unique fixed complete scan b f k le uPad uAfter
  have count := actual_queue_from_full_J M g order unique fixed pos b f k le jPad jAfter
  refine ⟨ranks,mass,?_⟩
  unfold hybridQueue
  dsimp only at mass count ⊢
  rw [←mass]
  change (waitingSet M ∅ b (state k)).card+(state k).services=_ at count
  rw [ranks] at count
  dsimp only [state,qs,init] at count
  omega

end GTAll.Service
