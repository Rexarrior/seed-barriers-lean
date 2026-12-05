import GTAll.PathTheorem

namespace GTAll.Path

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {l r a b : ℝ}

def includeTime (la : l≤a) (br : b≤r) (t : Time a b) : Time l r :=
  ⟨t.val,la.trans t.property.1,t.property.2.trans br⟩

def increments (la : l≤a) (ab : a≤b) (br : b≤r) (f : Time l r → ℝ) (t : Time a b) :=
  f (includeTime la br t)-f (includeTime la br (start ab))

/-- Exact increment form on any closed deterministic subinterval of the original interval. -/
theorem path_increments (la : l≤a) (ab : a≤b) (br : b≤r) (X : ι → Ω → Time l r → ℝ)
    (hm : ∀ i,Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i x,X i x (start (la.trans (ab.trans br)))=0) (mono : ∀ i x,Monotone (X i x))
    (rc : ∀ i x t,ContinuousWithinAt (X i x) (Set.Ici t) t)
    (endLp : ∀ i, MemLp (fun x => X i x (finish (la.trans (ab.trans br)))) 2 μ) :
    let Z := fun i x => increments la ab br (X i x)
    Measurable (fun x => ⨆ t, |centered Z μ x t|) ∧
    Integrable (fun x => (⨆ t, |centered Z μ x t|)^2) μ ∧
    (∫ x,(⨆ t, |centered Z μ x t|)^2 ∂μ) ≤
      16*∑ i,∫ x,(X i x (includeTime la br (finish ab))-X i x (includeTime la br (start ab)))^2 ∂μ := by
  let h := la.trans (ab.trans br)
  let e := includeTime la br
  have ce : Continuous e := continuous_subtype_val.subtype_mk _
  have me : Monotone e := fun _ _ ht => ht
  have m : Measurable (increments la ab br) := measurable_pi_iff.mpr (fun t =>
    (measurable_pi_apply _).sub (measurable_pi_apply _))
  have lp (i : ι) (t : Time l r) : MemLp (fun x => X i x t) 2 μ := by
    apply (endLp i).mono' ((measurable_pi_apply t).comp (hm i)).aestronglyMeasurable
    apply Eventually.of_forall; intro x
    have p : 0≤X i x t := hz i x ▸ mono i x (show start h≤t from t.property.1)
    change ‖X i x t‖≤X i x (finish h)
    rw [Real.norm_eq_abs,abs_of_nonneg p]
    exact mono i x t.property.2
  apply monotone_paths ab (fun i => increments la ab br ∘ X i) (fun i => m.comp (hm i))
    (hi.comp _ (fun _ => m))
  · intro i x; simp [increments]
  · intro i x t u htu; exact sub_le_sub_right (mono i x (me htu)) _
  · intro i x t
    exact ((rc i x (e t)).comp ce.continuousWithinAt (fun _ ht => me ht)).sub continuousWithinAt_const
  · intro i; exact (lp i _).sub (lp i _)

end GTAll.Path
