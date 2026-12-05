import GTAll.PrescribedGaussianPathTail
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory

/-- A finite first crossing of an upper barrier and a low terminal value
cost at most the opposite terminal tail. Only symmetry of the single
future increment and independence from the finite past enter. -/
theorem finite_joint_terminal_reflection {I Ω : Type*} [Fintype I] [LinearOrder I] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℝ) (Y : Ω → ℝ)
    (xm : ∀ i,Measurable (X i)) (ym : Measurable Y) (a b : ℝ)
    (past : ∀ i,IndepFun (fun ω (j : {j : I // j ≤ i}) => X j.val ω) (fun ω => Y ω-X i ω) P)
    (symmetry : ∀ i,P.real {ω | Y ω-X i ω<b-a}=P.real {ω | a-b<Y ω-X i ω}) :
    P.real ({ω | ∃ i,a<X i ω} ∩ {ω | Y ω<b})≤P.real {ω | 2*a-b<Y ω} := by
  classical
  let hit (i : I) := {ω | a<X i ω ∧ ∀ j < i,X j ω≤a}
  let gate (i : I) : Set ({j : I // j ≤ i} → ℝ) :=
    (Function.eval (⟨i,le_rfl⟩ : {j : I // j ≤ i})) ⁻¹' Ioi a ∩
    ⋂ j : {j : I // j < i},(Function.eval (⟨j.val,j.property.le⟩ : {j : I // j ≤ i})) ⁻¹' Iic a
  have gm i : MeasurableSet (gate i) := (measurable_pi_apply _ measurableSet_Ioi).inter
    (MeasurableSet.iInter (fun _ => measurable_pi_apply _ measurableSet_Iic))
  let A i (ω : Ω) (j : {j : I // j ≤ i}) := X j.val ω
  have gt (i : I) : A i ⁻¹' gate i=hit i := by
    ext ω
    simp only [gate,A,hit,Set.mem_preimage,Set.mem_inter_iff,mem_iInter,Function.eval,Set.mem_Ioi,Set.mem_Iic,mem_setOf_eq,Subtype.forall]
  have hm i : MeasurableSet (hit i) := gt i ▸ ((gm i).preimage (measurable_pi_lambda _ (fun j => xm j.val)))
  have dj : Pairwise (fun i j => Disjoint (hit i) (hit j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne ne with h|h
    · exact (not_lt_of_ge (hj.2 i h)) hi.1
    · exact (not_lt_of_ge (hi.2 j h)) hj.1
  have part : {ω | ∃ i,a<X i ω}=⋃ i,hit i := by
    ext ω
    constructor
    · rintro ⟨i,yes⟩
      let F := univ.filter (fun j => a<X j ω)
      have ine : i∈F := mem_filter.mpr ⟨mem_univ _,yes⟩
      let j := F.min' ⟨i,ine⟩
      have mem : j∈F := F.min'_mem _
      apply mem_iUnion.mpr
      refine ⟨j,(mem_filter.mp mem).2,?_⟩
      intro k before
      exact le_of_not_gt (fun early => (not_le_of_gt before) (F.min'_le k (mem_filter.mpr ⟨mem_univ _,early⟩)))
    · intro h
      obtain ⟨i,hit⟩ := mem_iUnion.mp h
      exact ⟨i,hit.1⟩

  let D i (ω : Ω) := Y ω-X i ω
  have dm i : Measurable (D i) := ym.sub (xm i)
  have pair (i : I) (U : Set ℝ) (um : MeasurableSet U) :
      P.real (hit i∩(D i ⁻¹' U))=P.real (hit i)*P.real (D i ⁻¹' U) := by
    have ind := (past i).measure_inter_preimage_eq_mul (gate i) U (gm i) um
    change P ((A i ⁻¹' gate i)∩(D i ⁻¹' U))=P (A i ⁻¹' gate i)*P (D i ⁻¹' U) at ind
    rw [gt i] at ind
    exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
  have pieces (U : Set ℝ) (um : MeasurableSet U) :
      P.real (⋃ i,hit i∩(D i ⁻¹' U))=∑ i,P.real (hit i∩(D i ⁻¹' U)) :=
    measureReal_iUnion_fintype (fun i j ne => (dj ne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun i => (hm i).inter (dm i um))
  have low : ({ω | ∃ i,a<X i ω}∩{ω | Y ω<b}) ⊆ ⋃ i,hit i∩(D i ⁻¹' Iio (b-a)) := by
    rintro ω ⟨h,y⟩
    rw [part] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    change Y ω-X i ω<b-a
    exact sub_lt_sub y hi.1
  have high : (⋃ i,hit i∩(D i ⁻¹' Ioi (a-b))) ⊆ {ω | 2*a-b<Y ω} := by
    intro ω h
    obtain ⟨i,hi,hz⟩ := mem_iUnion.mp h
    change a-b<Y ω-X i ω at hz
    change 2*a-b<Y ω
    linarith only [hi.1,hz]
  apply (measureReal_mono (μ:=P) low).trans
  apply le_trans _ (measureReal_mono (μ:=P) high)
  rw [pieces _ measurableSet_Iio,pieces _ measurableSet_Ioi]
  apply le_of_eq (sum_congr rfl ?_)
  intro i _
  rw [pair _ _ measurableSet_Iio,pair _ _ measurableSet_Ioi]
  exact congrArg (P.real (hit i)*·) (symmetry i)
end GTAll.Prescribed
