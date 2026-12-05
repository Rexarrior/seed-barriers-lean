import GTAll.PrescribedAtomlessShift
import GTAll.PrescribedSequentialPathLimit
namespace GTAll.Prescribed
open Set MeasureTheory Filter Topology

/-- A path of positive initial height attaining minimum zero on a
compact interval also attains it after one strictly positive
deterministic cut from a countable family. -/
theorem positive_start_minimum_after_cut (f : ℝ → ℝ) {R : ℝ} (rp : 0<R)
    (cont : ContinuousOn f (Icc 0 R)) (start : 0<f 0) (zero : sInf (f '' Icc 0 R)=0) :
    ∃ k : ℕ,let h := R/((k:ℝ)+1)
      0<h ∧ h≤R ∧ sInf (f '' Icc h R)=0 := by
  obtain ⟨t,ht,mn⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr rp.le) cont
  have least : IsLeast (f '' Icc 0 R) (f t) := ⟨⟨t,ht,rfl⟩,fun _ ⟨v,hv,e⟩ => e ▸ mn hv⟩
  have ft : f t=0 := least.csInf_eq.symm.trans zero
  have tp : 0<t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith only [start,ft])
  obtain ⟨k,big⟩ := exists_nat_gt (R/t)
  let h := R/((k:ℝ)+1)
  have den : 0<(k:ℝ)+1 := by positivity
  have inside : h≤t := (div_le_iff₀ den).mpr (by linarith only [(div_lt_iff₀ tp).mp big,tp])
  have last : IsLeast (f '' Icc h R) (f t) := by
    refine ⟨⟨t,⟨inside,ht.2⟩,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact mn ⟨(div_nonneg rp.le den.le).trans hv.1,hv.2⟩
  exact ⟨k,div_pos rp den,inside.trans ht.2,last.csInf_eq.trans ft⟩

/-- Countable transfer from atomless positive cuts to the full compact
minimum. Path continuity and positive starting height are needed only
almost everywhere. -/
theorem compact_zero_from_cut_nulls {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ → ℝ) {R : ℝ} (rp : 0<R)
    (paths : ∀ᵐ ω ∂P,ContinuousOn (f ω) (Icc 0 R) ∧ 0<f ω 0)
    (cut : ∀ k : ℕ,P {ω | sInf (f ω '' Icc (R/((k:ℝ)+1)) R)=0}=0) :
    P {ω | sInf (f ω '' Icc 0 R)=0}=0 := by
  have avoid (k : ℕ) : ∀ᵐ ω ∂P,sInf (f ω '' Icc (R/((k:ℝ)+1)) R)≠0 := by
    rw [ae_iff]
    simpa only [not_not] using cut k
  have global : ∀ᵐ ω ∂P,sInf (f ω '' Icc 0 R)≠0 := by
    filter_upwards [paths,ae_all_iff.mpr avoid] with ω good no
    intro point
    obtain ⟨k,_,_,later⟩ := positive_start_minimum_after_cut (f ω) rp good.1 good.2 point
    exact no k later
  simpa only [not_not] using ae_iff.mp global
end GTAll.Prescribed
