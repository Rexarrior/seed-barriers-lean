import GTAll.DeadlineActualQueryProperties
import GTAll.DeadlineJAddressRead
import GTAll.DeadlineAddressFibers

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Revealment MeasureTheory GTAll.Marks
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

private noncomputable def freeQuery {I : Type*} (free : Finset (Sym2 V)) (q : I → Option (V × V))
    (i : I) : ↥free ⊕ I :=
  match q i with
  | none => .inr i
  | some (u,v) => if h : s(u,v)∈free then .inl ⟨s(u,v),h⟩ else .inr i

omit [Fintype V] in
private theorem include_free_query {I : Type*} (free : Finset (Sym2 V)) (q : I → Option (V × V))
    (ok : ∀ i u v,q i=some (u,v) → s(u,v)∈free) (i : I) :
    Sum.map Subtype.val id (freeQuery free q i)=packedQuery q i := by
  cases eq : q i with
  | none => simp [freeQuery,packedQuery,eq]
  | some e => rcases e with ⟨u,v⟩; simp [freeQuery,packedQuery,eq,ok i u v eq]

/-- Joint product law of the completed original physical U and J word at each
fixed environment, seed set, and numerical delay vector. Inputs are exactly the
original undirected free Bernoulli bits and one private Bernoulli bit per cell.
No label-selection, rank or service-time conditioning enters this equality. -/
theorem original_physical_word_law (M : Model V C) (g : Geometry M) (pos : ∀ v∈M.slow,0<M.threshold v)
    (f : ℕ) (order : List (C × V)) (uniq : (order.map Prod.snd).Nodup)
    (fixed : ∀ a∈order,M.component a.2=some a.1) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let n := Fintype.card V
    let I := PhysicalCell V f n
    let D := randomEdges M.slow
    let s := initial order ∅
    let F (x : (↥D ⊕ I) → Bool) := physicalWord M (liftFree D (fun e => x (.inl e))) f n s (fun i => x (.inr i))
    (Measure.pi (fun _ : ↥D ⊕ I => μ)).map F=Measure.pi (fun _ : I => μ) := by
  let n := Fintype.card V
  let I := PhysicalCell V f n
  let D := randomEdges M.slow
  let s := initial order (∅ : Finset C)
  let X := (↥D ⊕ I) → Bool
  let edge (x : X) := liftFree D (fun e => x (.inl e))
  let fill (x : X) (i : I) := x (.inr i)
  let F (x : X) := physicalWord M (edge x) f n s (fill x)
  let Q (x : X) := actualQueries M (edge x) f n s (fill x)
  have props (x : X) := actual_query_properties M g pos (edge x) f n order uniq fixed (fill x)
  have all (x : X) : ((lastTraceState M (edge x) f s).history.map Event.vertex).Nodup :=
    (valid_prefix M g ∅ ∅ (edge x) f s (initial_valid M order ∅ uniq fixed) _ List.prefix_rfl).unique
  let addr (x : X) : I ↪ (↥D ⊕ I) := ⟨freeQuery D (Q x),fun {i j} h =>
    (props x).1 (by
      have eq := congrArg (Sum.map (Subtype.val : ↥D → Sym2 V) (id : I → I)) h
      simpa only [include_free_query D (Q x) (props x).2] using eq)⟩
  apply completed_address_fibers μ F addr
  · intro x i
    have read : F x i=((Q x) i).elim (fill x i) (fun a => edge x s(a.1,a.2)) := by
      rcases i with ⟨i,v⟩|⟨v,i⟩
      · exact actual_U_reads_query M (edge x) f n s rfl (fill x) i v
      · exact actual_J_reads_query M (edge x) f n s (fill x) v i (all x)
    change F x i=x (freeQuery D (Q x) i)
    rw [read]
    cases q : Q x i with
    | none => simp [freeQuery,q,fill]
    | some a =>
      obtain ⟨u,v⟩ := a
      have live : s(u,v)∈D := (props x).2 i u v q
      simp [freeQuery,q,edge,liftFree,live]
  · intro x y same
    have room : (lastTraceState M (edge x) f s).history.length≤n := by
      simpa [n] using (all x).length_le_card
    have selectors := word_determines_queries M pos (edge x) (edge y) f n s (fill x) (fill y) room same
    apply Function.Embedding.ext
    intro i
    exact congrArg (fun q => freeQuery D q i) selectors

end GTAll.Service
