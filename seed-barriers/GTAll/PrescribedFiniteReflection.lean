import GTAll.AnnealedGaussianTail
namespace GTAll.Prescribed
open Finset Set MeasureTheory ProbabilityTheory

/-- A centered Gaussian (also with zero variance) has at least one
half of its mass on the closed positive half-line. -/
theorem centered_gaussian_nonnegative_half (v : NNReal) :
    1/2≤(gaussianReal 0 v).real (Ici (0:ℝ)) := by
  let Q := gaussianReal 0 v
  have reflection : Q.map (fun y : ℝ => (-1:ℝ)*y)=Q := by
    dsimp only [Q]
    rw [gaussianReal_map_const_mul]
    simp
  have eq : Q.real (Ici (0:ℝ))=Q.real (Iic (0:ℝ)) := by
    calc _ = (Q.map (fun y : ℝ => (-1:ℝ)*y)).real (Ici (0:ℝ)) := by rw [reflection]
         _ = _ := by
           rw [map_measureReal_apply (show Measurable (fun y : ℝ => (-1:ℝ)*y) from measurable_const.mul measurable_id) measurableSet_Ici]
           congr 1
           ext z
           change 0≤(-1:ℝ)*z ↔ z≤0
           simp
  have sub : (Ici (0:ℝ))ᶜ ⊆ Iic 0 := fun z h => (lt_of_not_ge (show ¬0≤z from h)).le
  have upper := measureReal_mono (μ:=Q) sub
  rw [measureReal_compl measurableSet_Ici,measureReal_univ_eq_one,←eq] at upper
  linarith only [upper]

/-- First-crossing argument on any finite set of ordered observation
times. Independence is used only for the increment from each observation
to the terminal time, against the vector of previous observations. -/
theorem finite_reflection_upper {I Ω : Type*} [Fintype I] [LinearOrder I] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℝ) (Y : Ω → ℝ)
    (xm : ∀ i,Measurable (X i)) (ym : Measurable Y) (a : ℝ)
    (past : ∀ i,IndepFun (fun ω (j : {j : I // j ≤ i}) => X j.val ω) (fun ω => Y ω-X i ω) P)
    (median : ∀ i,1/2≤P.real {ω | 0≤Y ω-X i ω}) :
    P.real {ω | ∃ i,a<X i ω}≤2*P.real {ω | a<Y ω} := by
  classical
  let hit (i : I) := {ω | a<X i ω ∧ ∀ j < i,X j ω≤a}
  let tail (i : I) := {ω | 0≤Y ω-X i ω}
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
  have tm i : MeasurableSet (tail i) := measurableSet_le measurable_const (ym.sub (xm i))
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
  have pair (i) : P.real (hit i ∩ tail i)=P.real (hit i)*P.real (tail i) := by
    have ind := (past i).measure_inter_preimage_eq_mul (gate i) (Ici (0:ℝ)) (gm i) measurableSet_Ici
    change P ((A i ⁻¹' gate i) ∩ tail i)=P (A i ⁻¹' gate i)*P (tail i) at ind
    rw [gt i] at ind
    exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
  have included : (⋃ i,hit i ∩ tail i) ⊆ {ω | a<Y ω} := by
    intro ω h
    obtain ⟨i,hi,inc⟩ := mem_iUnion.mp h
    change 0≤Y ω-X i ω at inc
    exact hi.1.trans_le (sub_nonneg.mp inc)
  have good := measureReal_mono (μ:=P) included
  rw [measureReal_iUnion_fintype (fun i j ne => (dj ne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun i => (hm i).inter (tm i))] at good
  rw [part,measureReal_iUnion_fintype dj hm]
  have paid := sum_le_sum (s:=univ) (fun i _ => (mul_le_mul_of_nonneg_left (median i) (measureReal_nonneg (μ:=P) (s:=hit i))).trans_eq (pair i).symm)
  rw [←sum_mul] at paid
  linarith only [paid,good]
end GTAll.Prescribed
