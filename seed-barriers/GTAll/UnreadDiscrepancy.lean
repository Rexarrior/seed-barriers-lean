import GTAll.ServiceRecord

namespace GTAll.Service

open Finset GTAll.Revealment
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

/-- Forcing an edge outside the physical lower record cannot change even the
    first bundle, the stopping reason encoded by the deadline, or a later row.
    All the sampled values other than this edge are kept fixed. -/
theorem force_unread_same_trace (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (e : Sym2 V) (f : ℕ) (s : State V C)
    (unused : e ∉ readEdges M (((bundles M T blocked (Function.update b e false) f s).foldl
      (appendBundle M) s).history)) :
    bundles M T blocked (Function.update b e true) f s =
      bundles M T blocked (Function.update b e false) f s := by
  symm
  apply completed_history_cylinder M g
  intro i hi
  have ne : i≠e := fun eq => unused (eq ▸ hi)
  simp [Function.update_of_ne ne]

/-- An edge that causes an actual discrepancy has a previously used endpoint
    in the lower record. This excludes a forced mixed edge from every potential
    fresh block whose source and whole target were both unused below. -/
theorem discrepant_lower_endpoint (M : Model V C) (g : Geometry M) (T : Finset V)
    (blocked : Finset C) (b : Edges V) (e : Sym2 V) (f : ℕ) (s : State V C)
    (diff : bundles M T blocked (Function.update b e true) f s ≠
      bundles M T blocked (Function.update b e false) f s) :
    ∃ v∈labels (((bundles M T blocked (Function.update b e false) f s).foldl
      (appendBundle M) s).history),v∈e := by
  have used : e∈readEdges M (((bundles M T blocked (Function.update b e false) f s).foldl
      (appendBundle M) s).history) := by
    by_contra h
    exact diff (force_unread_same_trace M g T blocked b e f s h)
  exact (mem_filter.mp used).2

end GTAll.Service
