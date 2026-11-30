import GTAll.PathTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace GTAll.Path
open MeasureTheory Set Real

/-- A single uniform arrival already shows that the continuum supremum in
the maximal inequality need not be attained. The exceptional samples have mass 1/2. -/
theorem uniform_arrival_maximum_exception :
    let P : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
    let G (t w : ℝ) := if 0<w ∧ w≤t then (1:ℝ) else 0
    let Z (t w : ℝ) := |G t w-∫ y,G t y ∂P|
    P univ=1 ∧ P.real (Ioc (1/2:ℝ) 1)=1/2 ∧
    ∀ w∈Ioc (1/2:ℝ) 1,(∀ t∈Icc (0:ℝ) 1,Z t w<w) ∧
      (∀ t∈Icc (0:ℝ) 1,∃ k∈Icc (0:ℝ) 1,Z t w<Z k w) := by
  intro P G Z
  have mean (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (∫ y,G t y ∂P)=t := by
    have eq : G t=(Ioc (0:ℝ) t).indicator (fun _ => (1:ℝ)) := by
      funext y; simp [G,Set.indicator_apply,Set.mem_Ioc]
    rw [eq,integral_indicator measurableSet_Ioc,setIntegral_const]
    have sub : Ioc (0:ℝ) t⊆Ioc 0 1 := fun _ h => ⟨h.1,h.2.trans ht.2⟩
    simp only [P,measureReal_def,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr sub,volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal ht.1,smul_eq_mul,mul_one]
  constructor
  · simp [P,volume_Ioc]
  constructor
  · have sub : Ioc (1/2:ℝ) 1⊆Ioc 0 1 := fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
    rw [measureReal_def,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr sub,volume_Ioc]
    norm_num
  intro w hw
  have wp : 0<w := lt_trans (by norm_num) hw.1
  have strict (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Z t w<w := by
    dsimp only [Z];rw [mean t ht]
    by_cases hit : w≤t
    · have ne : 0≤1-t := sub_nonneg.mpr ht.2
      simp only [G,wp,hit,and_self,if_true,abs_of_nonneg ne]
      linarith only [hit,hw.1]
    · simp [G,hit,abs_of_nonneg ht.1,lt_of_not_ge hit]
  refine ⟨strict,?_⟩
  intro t ht
  have zn : 0≤Z t w := abs_nonneg _
  obtain ⟨k,low,high⟩ := exists_between (strict t ht)
  have hk : k∈Icc (0:ℝ) 1 := ⟨zn.trans low.le,high.le.trans hw.2⟩
  refine ⟨k,hk,?_⟩
  have eq : Z k w=k := by simp [Z,mean k hk,G,not_le.mpr high,abs_of_nonneg hk.1]
  rwa [eq]
end GTAll.Path
