import GTAll.PrescribedGaussianPathTail
namespace GTAll.Prescribed
open Set MeasureTheory ProbabilityTheory Finset

/-- Countably many increments on a decreasing deterministic mesh are
independent. This derives the sparse near-zero input from the original
independence of a single future increment and a finite past vector. -/
theorem reverse_mesh_increments_independent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ)
    (future : ∀ T,0<T → ∀ t∈Set.Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Set.Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P)
    (t : ℕ → ℝ) (tn : ∀ i,0≤t i) (shrinks : StrictAnti t) :
    iIndepFun (fun i ω => B (t i) ω-B (t (i+1)) ω) P := by
  classical
  let d (i : ℕ) (ω : Ω) := B (t i) ω-B (t (i+1)) ω
  change iIndepFun d P
  apply (iIndepFun_iff _ d P).mpr
  intro S
  induction S using Finset.induction_on_min with
  | h0 => intro A _; simp
  | step i S smaller ih =>
    intro A cut
    have absent : i∉S := fun mem => (lt_irrefl _) (smaller i mem)
    have after := shrinks (Nat.lt_succ_self i)
    let times : (S ⊕ S) → ℝ := Sum.elim (fun j => t j.val) (fun j => t (j.val+1))
    let past (ω : Ω) (j : S ⊕ S) := B (times j) ω
    have within (j : S ⊕ S) : times j∈Set.Icc 0 (t (i+1)) := by
      cases j with
      | inl j => exact ⟨tn _,shrinks.antitone (smaller j.val j.property)⟩
      | inr j => exact ⟨tn _,shrinks.antitone (Nat.le_succ_of_le (smaller j.val j.property))⟩
    have independent := future (t i) ((tn _).trans_lt after) (t (i+1)) ⟨tn _,after.le⟩ _ times within
    have tail : MeasurableSet[(inferInstance : MeasurableSpace ((S ⊕ S) → ℝ)).comap past] (⋂ j∈S,A j) := by
      apply S.measurableSet_biInter
      intro j mem
      obtain ⟨D,md,eq⟩ := cut j (mem_insert_of_mem mem)
      let left : S ⊕ S := .inl ⟨j,mem⟩
      let right : S ⊕ S := .inr ⟨j,mem⟩
      let v (w : (S ⊕ S) → ℝ) := w left-w right
      exact ⟨v ⁻¹' D,((measurable_pi_apply left).sub (measurable_pi_apply right)) md,eq⟩
    have eq := independent.symm.meas_inter (cut i (mem_insert_self _ _)) tail
    rw [set_biInter_insert,prod_insert absent,eq,ih (fun j hj => cut j (mem_insert_of_mem hj))]
end GTAll.Prescribed
