import Hypercube.Statement
import Mathlib.Data.Fin.Tuple.Basic

/-! Adjacency and injectivity of concatenation in the statement's hypercube. -/
namespace Hypercube.Fibres
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
private abbrev Vertex (d : ℕ) := Fin d → Bool
variable {k t : ℕ}

private theorem diffAdj {d} {u v : Vertex d} (h : DiffOne u v) : (hypercube d).Adj u v := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i,hi,hh⟩⟩

private theorem adjDiff {d} {u v : Vertex d} (h : (hypercube d).Adj u v) : DiffOne u v := by
  rcases h.2 with huv | ⟨i,hi,rest⟩
  · exact huv
  · exact ⟨i,Ne.symm hi,fun j hj => (rest j hj).symm⟩

theorem appendAcross {a b : Vertex k} (x : Vertex t) (h : (hypercube k).Adj a b) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append b x) := by
  obtain ⟨i,hi,hr⟩ := adjDiff h
  apply diffAdj
  refine ⟨Fin.castAdd t i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q hq => ?_) (fun q _ => ?_) j
  · simp only [Fin.append_left]
    exact hr q (fun e => hq (congrArg (Fin.castAdd t) e))
  · simp

theorem appendWithin (a : Vertex k) {x y : Vertex t} (h : (hypercube t).Adj x y) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append a y) := by
  obtain ⟨i,hi,hr⟩ := adjDiff h
  apply diffAdj
  refine ⟨Fin.natAdd k i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q _ => ?_) (fun q hq => ?_) j
  · simp
  · simp only [Fin.append_right]
    exact hr q (fun e => hq (congrArg (Fin.natAdd k) e))

theorem appendInj {u v : Vertex k} {x y : Vertex t} (h : Fin.append u x = Fin.append v y) :
    u = v ∧ x = y := by
  constructor
  · funext i; simpa using congrFun h (Fin.castAdd t i)
  · funext i; simpa using congrFun h (Fin.natAdd k i)

end Hypercube.Fibres
