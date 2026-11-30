import GTAll.SimpleAssignment

namespace GTAll.Clocks

open MeasureTheory Finset Set

/-- Flattening all rows into the original half-edge set preserves the entire
    joint measure. Degrees can vary and rows of degree zero are included. -/
theorem flatten_law {V : Type*} [Fintype V] (d : V → ℕ) :
    MeasurePreserving (fun (w : ∀ i,Fin (d i) → ℝ) (e : Σ i,Fin (d i)) => w e.1 e.2)
      (Measure.pi (fun i => Measure.pi (fun _ : Fin (d i) => lifetime)))
      (Measure.pi (fun _ : Σ i,Fin (d i) => lifetime)) := by
  have m : Measurable (fun (w : ∀ i,Fin (d i) → ℝ) (e : Σ i,Fin (d i)) => w e.1 e.2) :=
    measurable_pi_lambda _ (fun e => (measurable_pi_apply e.2).comp (measurable_pi_apply e.1))
  refine ⟨m,(Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have pre : (fun (w : ∀ i,Fin (d i) → ℝ) (e : Σ i,Fin (d i)) => w e.1 e.2) ⁻¹' (Set.univ.pi s)=
      Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i,j⟩)) := by
    ext w; simp [Set.mem_pi,Sigma.forall]
  rw [pre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_sigma]

/-- Regrouping independent row clocks and the independent vertex-specific
    thresholds produces exactly the row measure used to compute H and D. -/
theorem clock_threshold_rows {V : Type*} [Fintype V] (d : V → ℕ) (ν : V → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun z : (∀ i,Fin (d i) → ℝ) × (V → ℕ) => fun i => (z.1 i,z.2 i))
      ((Measure.pi (fun i => Measure.pi (fun _ : Fin (d i) => lifetime))).prod (Measure.pi ν))
      (Measure.pi (fun i => clockRowLaw (d i) (ν i))) := by
  let P := fun i => Measure.pi (fun _ : Fin (d i) => lifetime)
  let e : (∀ i,(Fin (d i) → ℝ) × ℕ) ≃ᵐ ((∀ i,Fin (d i) → ℝ) × (V → ℕ)) :=
    { toFun := fun w => (fun i => (w i).1,fun i => (w i).2)
      invFun := fun w i => (w.1 i,w.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_pi_lambda _ (fun i => measurable_fst.comp (measurable_pi_apply i))).prodMk
        (measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i)))
      measurable_invFun := measurable_pi_lambda _ (fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)) }
  change MeasurePreserving e.symm _ _
  apply MeasurePreserving.symm e
  refine ⟨e.measurable,?_⟩
  refine (Measure.FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((Measure.FiniteSpanningSetsIn.pi fun i => (P i).toFiniteSpanningSetsIn).prod
    (Measure.FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn))) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (Measure.FiniteSpanningSetsIn.pi (fun i => (P i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (Measure.FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨s,⟨s,_,rfl⟩,⟨_,⟨t,_,rfl⟩,rfl⟩⟩
    rw [MeasurableEquiv.map_apply]
    have pre : e ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t)=Set.univ.pi (fun i => s i ×ˢ t i) := by
      ext w; simp [e,Set.mem_pi,forall_and]
    simp_rw [pre,Measure.pi_pi,clockRowLaw,Measure.prod_prod,Measure.pi_pi,Finset.prod_mul_distrib]; rfl

end GTAll.Clocks
