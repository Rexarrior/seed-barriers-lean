import GTAll.OrdinaryPowerSums
import GTAll.CountMomentTransfer

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical

theorem power_under_graph_iso {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (e : G ≃g H) (j : ℕ) :
    ordinaryPower G (j+1)=ordinaryPower H (j+1) := by
  classical
  have root (v : V) : ordinaryRootSize G v=ordinaryRootSize H (e v) := by
    let S := univ.filter (fun w => G.Reachable v w)
    have sets : S.map e.toEquiv.toEmbedding=univ.filter (fun t => H.Reachable (e v) t) := by
      ext w
      obtain ⟨a,rfl⟩ := e.surjective w
      constructor
      · intro hit
        obtain ⟨z,hz,eq⟩ := mem_map.mp hit
        have id : z=a := e.injective eq
        subst z
        exact mem_filter.mpr ⟨mem_univ _,SimpleGraph.Iso.reachable_iff.mpr (mem_filter.mp hz).2⟩
      · intro hit
        exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,SimpleGraph.Iso.reachable_iff.mp (mem_filter.mp hit).2⟩,rfl⟩
    change S.card=_
    rw [←card_map (f:=e.toEquiv.toEmbedding),sets]; rfl
  rw [ordinary_power_roots,ordinary_power_roots]
  simp_rw [root]
  exact e.toEquiv.sum_comp (fun w => (ordinaryRootSize H w:ℝ)^j)

private def renamedAddress {V W : Type*} (n : ℕ) (e : V ≃ W) : Address n V ↪ Address n W :=
  (Function.Embedding.sumMap ⟨Sym2.map e,Sym2.map.injective e.injective⟩
    ((Function.Embedding.refl (Fin n)).prodMap e.toEmbedding))

/-- Any scalar observable of a component power sum has exactly the same
integral on isomorphic label sets of the same size, on the original graph law. -/
theorem renamed_power_payoff {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (n j : ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] (pay : ℝ → ℝ) :
    (∫ x : Address n W → Bool,pay (ordinaryPower (graph x) (j+1)) ∂Measure.pi (fun _ => μ))=
      ∫ y : Address n V → Bool,pay (ordinaryPower (graph y) (j+1)) ∂Measure.pi (fun _ => μ) := by
  let addr := renamedAddress n e
  let res (x : Address n W → Bool) (i : Address n V) := x (addr i)
  have iso (x : Address n W → Bool) : graph (res x) ≃g graph x := by
    refine ⟨e,?_⟩
    intro a b
    change (e a≠e b ∧ x (.inl s(e a,e b))=true) ↔ (a≠b ∧ x (.inl s(e a,e b))=true)
    simp only [ne_eq,e.injective.eq_iff]
  have eq (x : Address n W → Bool) := (power_under_graph_iso _ _ (iso x) j).symm
  let f (y : Address n V → Bool) := pay (ordinaryPower (graph y) (j+1))
  have pull := independent_subset μ addr
  change (Measure.pi _).map res=_ at pull
  simp_rw [eq]
  change (∫ x,f (res x) ∂Measure.pi _)=_
  rw [←integral_map (measurable_of_countable res).aemeasurable (measurable_of_countable f).aestronglyMeasurable,pull]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a fixed count m all label fibers have the same graph power law,
including the second moment. No extra variance of fiber means is lost. -/
theorem fixed_count_power_payoff (n m j : ℕ) (R : V → ℕ) (count : Fintype.card (Ordinary R)=m)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (pay : ℝ → ℝ) :
    (∫ x : Address n V → Bool,pay (ordinaryPower ((graph x).induce {v | R v=1}) (j+1))
      ∂Measure.pi (fun _ => μ))=
      ∫ y : Address m (Fin m) → Bool,pay (ordinaryPower (graph y) (j+1)) ∂Measure.pi (fun _ => μ) :=
  (induced_payoff_integral n m R μ (fun G => pay (ordinaryPower G (j+1)))).trans
    (renamed_power_payoff (Fintype.equivFinOfCardEq count).symm m j μ pay)

end GTAll.Quenched
