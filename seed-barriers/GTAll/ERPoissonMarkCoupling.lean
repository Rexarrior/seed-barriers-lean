import GTAll.PoissonResponse
namespace GTAll.ERCenter
open MeasureTheory ProbabilityTheory Set Real
open Classical

/-- A coupling of the actual natural-valued Bernoulli and Poisson marks.
The mass removed at (0,0) is placed at (1,0). All positive Poisson
counts are paired with one. Both marginal identities hold for every set. -/
theorem bernoulli_poisson_mark_coupling (p : NNReal) (p1 : (p:ℝ)≤1) :
    ∃ Q : Measure (ℕ × ℕ), IsProbabilityMeasure Q ∧
      (∀ S : Set ℕ,Q.real (Prod.fst ⁻¹' S)=(if 0∈S then 1-(p:ℝ) else 0)+(if 1∈S then (p:ℝ) else 0)) ∧
      Q.map Prod.snd=poissonMeasure p ∧
      Q.real {v | v.1≠v.2}=(p:ℝ)*(1-exp (-(p:ℝ))) ∧ (p:ℝ)*(1-exp (-(p:ℝ)))≤(p:ℝ)^2 := by
  let P := poissonMeasure p
  let E := exp (-(p:ℝ))
  have ge : 1-(p:ℝ)≤E := by dsimp [E];linarith only [add_one_le_exp (-(p:ℝ))]
  let a : NNReal := ⟨1-(p:ℝ),sub_nonneg.mpr p1⟩
  let b : NNReal := ⟨E-(1-(p:ℝ)),sub_nonneg.mpr ge⟩
  let f (k : ℕ) := ((1:ℕ),k)
  let Q : Measure (ℕ × ℕ) := (a • Measure.dirac (0,0)+b • Measure.dirac (1,0))+
    (P.restrict ({0}:Set ℕ)ᶜ).map f
  have atom (k : ℕ) : P.real {k}=poissonPMFReal p k := by
    rw [measureReal_def,show P= (poissonPMF p).toMeasure from rfl,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal poissonPMFReal_nonneg
  have at0 : P.real {0}=E := by simp [atom,E,poissonPMFReal]
  have at1 : P.real {1}=E*(p:ℝ) := by simp [atom,E,poissonPMFReal]
  have ev (A : Set (ℕ × ℕ)) : Q.real A=
      (if (0,0)∈A then (a:ℝ) else 0)+(if (1,0)∈A then (b:ℝ) else 0)+
      P.real ((f ⁻¹' A) ∩ ({0}:Set ℕ)ᶜ) := by
    dsimp only [Q];rw [measureReal_add_apply,measureReal_add_apply,map_measureReal_apply (measurable_of_countable f) A.to_countable.measurableSet,
      measureReal_restrict_apply (f ⁻¹' A).to_countable.measurableSet]
    rw [measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
    by_cases h : (0,0)∈A <;> by_cases h' : (1,0)∈A <;>
      simp only [measureReal_def,Measure.dirac_apply' _ A.to_countable.measurableSet,Set.indicator_apply,h,h',if_true,if_false,Pi.one_apply,ENNReal.toReal_one,ENNReal.toReal_zero,mul_one,mul_zero]
  have compl : P.real ({0}:Set ℕ)ᶜ=1-E := by rw [measureReal_compl (measurableSet_singleton 0),measureReal_univ_eq_one,at0]
  have full : Q.real univ=1 := by rw [ev];simp [compl,a,b]
  haveI : IsProbabilityMeasure Q := ⟨by rw [←ofReal_measureReal (μ:=Q),full,ENNReal.ofReal_one]⟩
  refine ⟨Q,inferInstance,?_,?_,?_,?_⟩
  · intro S
    rw [ev]
    have eq : f ⁻¹' (Prod.fst ⁻¹' S) = (if 1∈S then univ else ∅) := by ext;by_cases h : 1∈S <;> simp [f,h]
    rw [eq]
    by_cases h : 0∈S <;> by_cases h' : 1∈S <;> simp [h,h',a,b,compl]
  · ext S hs
    apply (measureReal_eq_measureReal_iff).mp
    rw [map_measureReal_apply measurable_snd hs,ev]
    change (if 0∈S then (a:ℝ) else 0)+(if 0∈S then (b:ℝ) else 0)+P.real (S \ {0})=P.real S
    have part := measureReal_inter_add_diff (μ:=P) (s:=S) (measurableSet_singleton 0)
    by_cases h : 0∈S
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h),at0] at part
      simp only [if_pos h];change (1-(p:ℝ))+(E-(1-p))+_=P.real S;linarith only [part]
    · have zero : S∩{0}=∅ := by ext x;simp;intro hx e;exact h (e ▸ hx)
      rw [zero,measureReal_empty,zero_add] at part
      simp [h,part]
  · have diag := ev {v | v.1=v.2}
    have seteq : f ⁻¹' {v | v.1=v.2} ∩ ({0}:Set ℕ)ᶜ={1} := by ext x;simp [f,eq_comm];omega
    rw [seteq,at1] at diag
    change Q.real {v | v.1=v.2}ᶜ=_
    rw [measureReal_compl (Set.to_countable _).measurableSet,measureReal_univ_eq_one,diag]
    simp [a,E];ring
  · rw [sq];exact mul_le_mul_of_nonneg_left (by change 1-E≤_;linarith only [ge]) p.coe_nonneg
end GTAll.ERCenter
