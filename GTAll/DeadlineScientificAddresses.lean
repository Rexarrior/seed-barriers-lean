import GTAll.DeadlineFlatWord

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

abbrev ObservedBundle (V C : Type*) := V × ℝ × List (C × V)

def observedSeen (init : Finset C) (obsList : List (ObservedBundle V C)) (i : ℕ) : Finset C :=
  init ∪ ((obsList.take i).flatMap (fun q => q.2.2.map Prod.fst)).toFinset

/-- For every scientific cell, reconstruct the directed physical edge that was
consulted, or the private filler designation, using only the completed word and
its observable physical trajectory. -/
noncomputable def queriedPair (M : Model V C) {f n : ℕ} (seen : Finset C)
    (obsList : List (ObservedBundle V C)) (L : List V) (w : PhysicalCell V f n → Bool) :
    PhysicalCell V f n → Option (V × V)
  | .inl (i,v) => match obsList[i.val]?, M.component v with
    | some q,some c => if c∉observedSeen seen obsList i.val then some (q.1,v) else none
    | _,_ => none
  | .inr (v,i) => match L[i.val]? with
    | none => none
    | some u =>
      let past := List.ofFn (fun k : Fin i.val => w (.inr (v,k.castLE i.isLt.le)))
      if v∈M.slow ∧ v∉M.seed ∧ (past.filter id).length<M.threshold v then some (u,v) else none

noncomputable def actualQueries (M : Model V C) (b : Edges V) (f n : ℕ) (s : State V C)
    (fill : PhysicalCell V f n → Bool) :=
  queriedPair M s.seen ((bundles M ∅ ∅ b f s).map bundleObservation)
    ((lastTraceState M b f s).history.map Event.vertex) (physicalWord M b f n s fill)

/-- The full vector of scientific/filler selectors is determined on every fiber
of the actual word map, with no arbitrary tie breaking in the inverse. -/
theorem word_determines_queries (M : Model V C) (pos : ∀ v∈M.slow,0<M.threshold v)
    (b b' : Edges V) (f n : ℕ) (s : State V C) (fill fill' : PhysicalCell V f n → Bool)
    (room : (lastTraceState M b f s).history.length≤n)
    (same : physicalWord M b f n s fill=physicalWord M b' f n s fill') :
    actualQueries M b f n s fill=actualQueries M b' f n s fill' := by
  obtain ⟨obsList,states⟩ := word_determines_trace M pos b b' f n s fill fill' room same
  simp only [actualQueries,obsList,states.1,same]

end GTAll.Service
