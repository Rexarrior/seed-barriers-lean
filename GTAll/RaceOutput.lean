import GTAll.RaceWinner

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def gapLaw (m : ℕ) := expMeasure ((m:ℝ)+1)
instance (m : ℕ) : IsProbabilityMeasure (gapLaw m) := isProbabilityMeasureExponential (by positivity)
noncomputable def choiceLaw (m : ℕ) := (PMF.uniformOfFintype (Fin (m+1))).toMeasure
instance (m : ℕ) : IsProbabilityMeasure (choiceLaw m) := by unfold choiceLaw; infer_instance

theorem choice_atom (m : ℕ) (j : Fin (m+1)) : choiceLaw m {j}=ENNReal.ofReal (((m:ℝ)+1)⁻¹) := by
  rw [choiceLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,
    ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1; simp [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]

private theorem discrete_first_ext {A B : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (μ ν : Measure (A × B))
    (atoms : ∀ a (S : Set B),MeasurableSet S → μ (({a}:Set A) ×ˢ S)=ν (({a}:Set A) ×ˢ S)) : μ=ν := by
  classical
  ext D hd
  let rect := fun a : A => ({a}:Set A) ×ˢ (Prod.mk a ⁻¹' D)
  have meas (a : A) : MeasurableSet (rect a) := (measurableSet_singleton _).prod (hd.preimage measurable_prodMk_left)
  have dis : Pairwise (fun a b => Disjoint (rect a) (rect b)) := by
    intro a b h; apply Set.disjoint_left.mpr
    intro x xa xb; exact h (xa.1.symm.trans xb.1)
  have eq : D=⋃ a,rect a := by
    ext x; constructor
    · intro hx; exact mem_iUnion.mpr ⟨x.1,rfl,hx⟩
    · intro hx; obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      rcases x with ⟨x,y⟩
      have id : x=a := ha.1
      simpa [id] using ha.2
  rw [eq,measure_iUnion dis meas,measure_iUnion dis meas]
  exact tsum_congr (fun a => atoms a _ (hd.preimage measurable_prodMk_left))

/-- Actual winning label, waiting gap, and full relabelled residual array.
    The clock output has exactly the product law for any chosen reservation. -/
theorem adaptive_step {m : ℕ} (r : Fin (m+2)) :
    MeasurePreserving (winnerOutput r) (clockProduct (m+2))
      ((choiceLaw m).prod ((gapLaw m).prod (clockProduct m))) := by
  refine ⟨winner_output_measurable r,discrete_first_ext _ _ ?_⟩
  intro j D hD
  let F := fun w => (firstGap r j w,remainingGaps r j w)
  have same : (winnerOutput r) ⁻¹' (({j}:Set (Fin (m+1))) ×ˢ D) =ᵐ[clockProduct (m+2)]
      ((F ⁻¹' D) ∩ winnerCell r j : Set (Fin (m+2) → ℝ)) := by
    filter_upwards [clocks_injective (m+2)] with w inj
    apply propext
    change (firstWinner r w=j ∧ (firstGap r (firstWinner r w) w,remainingGaps r (firstWinner r w) w)∈D) ↔ F w∈D ∧ w∈winnerCell r j
    by_cases h : firstWinner r w=j
    · have hc := (winner_eq_cell r j inj).mp h
      simp [winnerOutput,F,h,hc]
    · have hc := (winner_eq_cell r j inj).not.mp h
      simp [winnerOutput,F,h,hc]
  have transition := congrArg (fun q : Measure (ℝ × (Fin m → ℝ)) => q D) (reserve_transition_law r j univ MeasurableSet.univ)
  simp only [preimage_univ,inter_univ,Measure.map_apply (measurable_transition r j) hD,Measure.restrict_apply ((measurable_transition r j) hD)] at transition
  have scale : (winnerTime m univ).prod (clockProduct m)=
      ENNReal.ofReal (((m:ℝ)+1)⁻¹) • ((gapLaw m).prod (clockProduct m)) := by
    apply Measure.prod_eq
    intro s t _ _
    simp [winnerTime,gapLaw,Measure.smul_apply,smul_eq_mul,mul_assoc]
  rw [Measure.map_apply (winner_output_measurable r) ((measurableSet_singleton _).prod hD),measure_congr same,
    Measure.prod_prod,choice_atom]
  apply transition.trans
  rw [scale,Measure.smul_apply,smul_eq_mul]

end GTAll.Clocks
