import GTAll.PathIncrements

namespace GTAll.Path

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {l r : ℝ}

/-- The probability-space version, allowing an arbitrary common null set of exceptional paths. -/
theorem monotone_paths_ae (h : l≤r) (X : ι → Ω → Time l r → ℝ)
    (hm : ∀ i,Measurable (X i)) (hi : iIndepFun X μ)
    (paths : ∀ᵐ x ∂μ, ∀ i,X i x (start h)=0 ∧ Monotone (X i x) ∧
      ∀ t,ContinuousWithinAt (X i x) (Set.Ici t) t)
    (endLp : ∀ i,MemLp (fun x => X i x (finish h)) 2 μ) :
    Integrable (fun x => (⨆ t, |centered X μ x t|)^2) μ ∧
    (∫ x,(⨆ t, |centered X μ x t|)^2 ∂μ) ≤ 16*∑ i,∫ x,(X i x (finish h))^2 ∂μ := by
  obtain ⟨N,sub,borel,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp paths)
  let Z (i : ι) (x : Ω) : Time l r → ℝ := if x∈N then fun _ => 0 else X i x
  have zmeas (i : ι) : Measurable (Z i) := Measurable.ite borel measurable_const (hm i)
  have eq : ∀ᵐ x ∂μ, ∀ i,Z i x=X i x := by
    filter_upwards [compl_mem_ae_iff.mpr hn] with x hx
    intro i; simp [Z,show x∉N from hx]
  have ze (i : ι) (t : Time l r) : (fun x => Z i x t)=ᵐ[μ] fun x => X i x t :=
    eq.mono (fun _ hx => congrFun (hx i) t)
  have law : iIndepFun Z μ := hi.congr (fun i => eq.mono (fun _ hx => (hx i).symm))
  have prop (x : Ω) (i : ι) : Z i x (start h)=0 ∧ Monotone (Z i x) ∧
      ∀ t,ContinuousWithinAt (Z i x) (Set.Ici t) t := by
    by_cases bad : x∈N
    · simp only [Z,if_pos bad]; exact ⟨trivial,monotone_const,fun _ => continuousWithinAt_const⟩
    · simp only [Z,if_neg bad]
      have all : ∀ j,X j x (start h)=0 ∧ Monotone (X j x) ∧
          ∀ t,ContinuousWithinAt (X j x) (Set.Ici t) t := Classical.byContradiction (fun hh => bad (sub hh))
      exact all i
  obtain ⟨_,integ,le⟩ := monotone_paths h Z zmeas law (fun i x => (prop x i).1)
    (fun i x => (prop x i).2.1) (fun i x => (prop x i).2.2) (fun i => (memLp_congr_ae (ze i _)).mpr (endLp i))
  have c (x : Ω) (hx : ∀ i,Z i x=X i x) (t : Time l r) : centered Z μ x t=centered X μ x t := by
    unfold centered
    apply Finset.sum_congr rfl; intro i _
    rw [hx,integral_congr_ae (ze i t)]
  have lhs : (fun x => (⨆ t, |centered Z μ x t|)^2)=ᵐ[μ] fun x => (⨆ t, |centered X μ x t|)^2 :=
    eq.mono (fun x hx => by simp only [c x hx])
  have right (i : ι) : (∫ x,(Z i x (finish h))^2 ∂μ)=∫ x,(X i x (finish h))^2 ∂μ :=
    integral_congr_ae ((ze i _).mono (fun _ hx => congrArg (·^2) hx))
  exact ⟨integ.congr lhs,by simpa only [integral_congr_ae lhs,right] using le⟩

/-- The increment inequality with the path conditions holding almost surely. -/
theorem path_increments_ae {a b : ℝ} (la : l≤a) (ab : a≤b) (br : b≤r)
    (X : ι → Ω → Time l r → ℝ) (hm : ∀ i,Measurable (X i)) (hi : iIndepFun X μ)
    (paths : ∀ᵐ x ∂μ, ∀ i,X i x (start (la.trans (ab.trans br)))=0 ∧ Monotone (X i x) ∧
      ∀ t,ContinuousWithinAt (X i x) (Set.Ici t) t)
    (endLp : ∀ i,MemLp (fun x => X i x (finish (la.trans (ab.trans br)))) 2 μ) :
    let Z := fun i x => increments la ab br (X i x)
    Integrable (fun x => (⨆ t, |centered Z μ x t|)^2) μ ∧
    (∫ x,(⨆ t, |centered Z μ x t|)^2 ∂μ) ≤
      16*∑ i,∫ x,(X i x (includeTime la br (finish ab))-X i x (includeTime la br (start ab)))^2 ∂μ := by
  let h := la.trans (ab.trans br)
  let e := includeTime la br
  have ce : Continuous e := continuous_subtype_val.subtype_mk _
  have me : Monotone e := fun _ _ ht => ht
  have m : Measurable (increments la ab br) := measurable_pi_iff.mpr (fun _ =>
    (measurable_pi_apply _).sub (measurable_pi_apply _))
  have lp (i : ι) (t : Time l r) : MemLp (fun x => X i x t) 2 μ := by
    apply (endLp i).mono' ((measurable_pi_apply t).comp (hm i)).aestronglyMeasurable
    filter_upwards [paths] with x hx
    have p : 0≤X i x t := (hx i).1 ▸ (hx i).2.1 (show start h≤t from t.property.1)
    change ‖X i x t‖≤X i x (finish h)
    rw [Real.norm_eq_abs,abs_of_nonneg p]
    exact (hx i).2.1 t.property.2
  apply monotone_paths_ae ab (fun i => increments la ab br ∘ X i) (fun i => m.comp (hm i))
    (hi.comp _ (fun _ => m))
  · filter_upwards [paths] with x hx
    intro i
    refine ⟨sub_self _,fun t u htu => sub_le_sub_right ((hx i).2.1 (me htu)) _,?_⟩
    intro t
    exact (((hx i).2.2 (e t)).comp ce.continuousWithinAt (fun _ ht => me ht)).sub continuousWithinAt_const
  · intro i; exact (lp i _).sub (lp i _)

end GTAll.Path
