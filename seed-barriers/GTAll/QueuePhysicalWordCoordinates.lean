import GTAll.DeadlineFlatWord
import GTAll.ServiceGraph

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private theorem next_free_agreement (M : Model V C) (g : Geometry M) (a b : Edges V)
    (same : ∀ e∈randomEdges M.slow,a e=b e) (s : State V C) : next M ∅ ∅ a s=next M ∅ ∅ b s := by
  have steps := bundles_on_original_coordinates M g ∅ ∅ a b same 1 s
  cases ha : next M ∅ ∅ a s <;> cases hb : next M ∅ ∅ b s <;> simp_all [bundles]

/-- A completed physical word on a simple graph depends on the original
unrevealed edge pairs and private filler values. The two inputs have
identical diagonal entries, as all actual simple graphs have zero diagonal. -/
theorem physical_word_original_coordinates (M : Model V C) (g : Geometry M)
    (a b : Edges V) (same : ∀ e∈randomEdges M.slow,a e=b e)
    (diag : ∀ v,a s(v,v)=b s(v,v)) (f n : ℕ) (s : State V C) (fill : PhysicalCell V f n → Bool) :
    physicalWord M a f n s fill=physicalWord M b f n s fill := by
  have incident (v : V) (hv : v∈M.slow) (w : V) : a s(v,w)=b s(v,w) := by
    by_cases eq : v=w
    · subst w; exact diag v
    · apply same
      exact mem_filter.mpr ⟨mem_univ _,fun h => eq (Sym2.mk_isDiag_iff.mp h),v,hv,Sym2.mem_mk_left _ _⟩
  have trace : lastTraceState M a f s=lastTraceState M b f s := by
    unfold lastTraceState
    rw [bundles_on_original_coordinates M g ∅ ∅ a b same]
  have cols (t : ℕ) (start : State V C) :
      physicalUColumns M a (uPrivate fill) t start=physicalUColumns M b (uPrivate fill) t start := by
    induction t generalizing start with
    | zero => rfl
    | succ t ih =>
      have step := next_free_agreement M g a b same start
      cases ha : next M ∅ ∅ a start with
      | none => simp [physicalUColumns,ha,←step]
      | some q =>
        have slow := (scheduled_properties M ∅ ∅ a start ha).1
        simp only [physicalUColumns,←step,ha]
        congr 1
        · funext v
          unfold physicalUColumn
          cases M.component v <;> simp [incident q.source.vertex slow]
        · exact ih _
  funext cell
  cases cell with
  | inl i => simp only [physicalWord,cols]
  | inr x =>
    obtain ⟨v,i⟩ := x
    simp only [physicalWord,trace]
    split_ifs with h
    · have hits : (fun e : Event V => a s(v,e.vertex))=(fun e : Event V => b s(v,e.vertex)) :=
        funext (fun e => incident v h.1 e.vertex)
      simp only [physicalJTape,hits]
    · rfl

end GTAll.Service
