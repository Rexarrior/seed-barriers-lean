import GTAll.ObservedComponentPresentations
namespace GTAll.Service
open GTAll.Quenched

/-- Eliminate presentation choices when comparing the same six tests in
an induced graph with the generic finite-component presentation. -/
noncomputable def canonicalDeadlineMask {V C : Type*} [Fintype V] [LinearOrder V] [Finite C]
    (M : Model V C) (o : List (C × V)) (c d q B D a C₀ C_m h : ℝ) : Prop :=
  @manuscriptDeadlineMask V C _ _ (Fintype.ofFinite C) (Classical.decEq C) M o c d q B D a C₀ C_m h

theorem deadline_mask_canonical {V C : Type*} [Fintype V] [LinearOrder V]
    (i : Fintype C) (e : DecidableEq C) (M : Model V C) (o : List (C × V)) (c d q B D a C₀ C_m h : ℝ) :
    @manuscriptDeadlineMask V C _ _ i e M o c d q B D a C₀ C_m h ↔
      @canonicalDeadlineMask V C _ _ i.finite M o c d q B D a C₀ C_m h := by
  letI := i
  unfold canonicalDeadlineMask
  rw [Subsingleton.elim i (Fintype.ofFinite C),Subsingleton.elim e (Classical.decEq C)]

noncomputable def canonicalZeroOrder {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (S : Finset (Fin n)) (timeZero : List (Fin n)) :=
  @graphInitial (Fin n) r H (Classical.decEq H.ConnectedComponent) S timeZero

theorem graph_initial_canonical {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (e : DecidableEq H.ConnectedComponent) (S : Finset (Fin n)) (timeZero : List (Fin n)) :
    @graphInitial (Fin n) r H e S timeZero=canonicalZeroOrder r H S timeZero := by
  cases Subsingleton.elim e (Classical.decEq H.ConnectedComponent)
  rfl

noncomputable def canonicalWalkOrder {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (w : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :=
  @graphWalk n r H (Classical.decEq H.ConnectedComponent) w

theorem graph_walk_canonical {n : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    (e : DecidableEq H.ConnectedComponent) (w : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    @graphWalk n r H e w=canonicalWalkOrder r H w := by
  cases Subsingleton.elim e (Classical.decEq H.ConnectedComponent)
  rfl

end GTAll.Service
