import GTAll.DeadlineRecoveredTrace
import GTAll.DeadlineRecoveredSelectors

namespace GTAll.Service
open Finset GTAll.Quenched
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

abbrev PhysicalCell (V : Type*) (f n : ℕ) := (Fin f × V) ⊕ (V × Fin n)

def uPrivate {f n : ℕ} (fill : PhysicalCell V f n → Bool) (i : ℕ) (v : V) : Bool :=
  if h : i<f then fill (.inl (⟨i,h⟩,v)) else false

def jPrivate {f n : ℕ} (fill : PhysicalCell V f n → Bool) (H : List (Event V))
    (v : V) (e : Event V) : Bool :=
  let i := (H.map Event.vertex).idxOf e.vertex
  if h : i<n then fill (.inr (v,⟨i,h⟩)) else false

/-- The actual output map uses one independent private address per destination
cell. Inactive target classes are filled as well, so the codomain is rectangular. -/
noncomputable def physicalWord (M : Model V C) (b : Edges V) (f n : ℕ) (s : State V C)
    (fill : PhysicalCell V f n → Bool) : PhysicalCell V f n → Bool :=
  let H := (lastTraceState M b f s).history
  fun c => match c with
  | .inl (i,v) => completedUValue (physicalUColumns M b (uPrivate fill) f s) (uPrivate fill) i v
  | .inr (v,i) =>
    if v∈M.slow ∧ v∉M.seed then
      physicalJTape M b H (jPrivate fill H) (fun w k => fill (.inr (w,k))) v i
    else fill (.inr (v,i))

/-- For attained words the trace and the cumulative physical state are
determined by the word, even for different graphs and different fillers. -/
theorem word_determines_trace (M : Model V C) (pos : ∀ v∈M.slow,0<M.threshold v)
    (b b' : Edges V) (f n : ℕ) (s : State V C) (fill fill' : PhysicalCell V f n → Bool)
    (room : (lastTraceState M b f s).history.length≤n)
    (same : physicalWord M b f n s fill=physicalWord M b' f n s fill') :
    (bundles M ∅ ∅ b f s).map bundleObservation=(bundles M ∅ ∅ b' f s).map bundleObservation ∧
      sameServicePrefix (lastTraceState M b f s) (lastTraceState M b' f s) := by
  apply reconstruct_original_trace M pos b b' f n s s ⟨rfl,rfl,rfl,rfl⟩ (uPrivate fill) (uPrivate fill')
    (uPrivate fill) (uPrivate fill') (jPrivate fill _) (jPrivate fill' _)
    (fun v i => fill (.inr (v,i))) (fun v i => fill' (.inr (v,i))) room
  · intro i hi v c _
    exact congrFun same (.inl (⟨i,hi⟩,v))
  · intro v slow seed
    funext i
    simpa [physicalWord,slow,seed] using congrFun same (.inr (v,i))

end GTAll.Service
