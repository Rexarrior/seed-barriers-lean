import GTAll.DeadlineFrozenEdges
namespace GTAll.ERCenter
open Finset GTAll.Marks GTAll.Quenched GTAll.Service

/-- Reassemble the entire graph, retaining the labelled observed ordinary graph
and each original unrevealed unordered edge incident to a threshold at least two. -/
def graphFromObservation {V : Type*} [Fintype V] [LinearOrder V] (r : V → ℕ)
    (H : SimpleGraph (Ordinary r)) (y : ↥(randomEdges (univ.filter (fun v => 2≤r v))) → Bool) : SimpleGraph V where
  Adj u v := (∃ a : r u=1,∃ b : r v=1,H.Adj ⟨u,a⟩ ⟨v,b⟩) ∨
    ∃ h : s(u,v)∈randomEdges (univ.filter (fun i => 2≤r i)), y ⟨s(u,v),h⟩=true
  symm u v h := by
    rcases h with ⟨a,b,ok⟩ | ⟨h,ok⟩
    · exact Or.inl ⟨b,a,ok.symm⟩
    · right
      rw [Sym2.eq_swap (a:=v) (b:=u)]
      exact ⟨h,ok⟩
  loopless u h := by
    rcases h with ⟨a,b,ok⟩ | ⟨h,_⟩
    · exact H.loopless _ ok
    · exact (mem_filter.mp h).2.1 (Sym2.mk_isDiag_iff.mpr rfl)

/-- Equality on all pairs in the true positive-threshold model. Consequently
it holds simultaneously for the closure from every possible seed set. -/
theorem graphFromObservation_original {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (r : V → ℕ) (positive : ∀ v,0<r v) (x : Address n V → Bool) :
    graphFromObservation r ((graph x).induce {v | r v=1}) (fun e => x (.inl e.val))=graph x := by
  ext u v
  constructor
  · rintro (⟨_,_,edge⟩ | ⟨valid,edge⟩)
    · exact edge
    · exact ⟨fun eq => (mem_filter.mp valid).2.1 (Sym2.mk_isDiag_iff.mpr eq),edge⟩
  · intro edge
    by_cases one : r u=1 ∧ r v=1
    · exact Or.inl ⟨one.1,one.2,edge⟩
    · have slow : 2≤r u ∨ 2≤r v := by have := positive u; have := positive v; omega
      have endpoint : ∃ i∈univ.filter (fun i => 2≤r i), i∈s(u,v) := by
        rcases slow with h | h
        · exact ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,Sym2.mem_mk_left _ _⟩
        · exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,Sym2.mem_mk_right _ _⟩
      exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,fun diag => edge.ne (Sym2.mk_isDiag_iff.mp diag),endpoint⟩,edge.2⟩
end GTAll.ERCenter
