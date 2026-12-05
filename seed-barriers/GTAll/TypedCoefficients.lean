import GTAll.TypedJets
import GTAll.ERThresholdLaw

namespace GTAll.TypedMargin
open MeasureTheory Finset Set GTAll.Rows GTAll.Prescribed GTAll.Clocks GTAll.ERCenter
set_option autoImplicit false

variable {V : Type*} [Fintype V]

private theorem fac (n k : ℕ) : n*(n-1).descFactorial k=n.descFactorial (k+1) := by
  cases n with
  | zero => simp
  | succ n => exact (Nat.succ_descFactorial_succ n k).symm

theorem atom_data (ν : Measure ℕ) [IsProbabilityMeasure ν] (positive : ν.real {0}=0) :
    thresholdCDF ν 0=0 ∧ thresholdCDF ν 1=ν.real {1} ∧
    thresholdCDF ν 2-2*thresholdCDF ν 1=ν.real {2}-ν.real {1} ∧
    (∀ j,thresholdCDF ν j∈Set.Icc 0 1) ∧ Monotone (thresholdCDF ν) ∧ ∀ j≥2,ν.real {2}≤thresholdCDF ν j := by
  have zero : thresholdCDF ν 0=0 := by simpa [thresholdCDF,show Set.Iic (0:ℕ)={0} by ext k; simp] using positive
  have one := cdf_step ν 0
  have two := cdf_step ν 1
  dsimp [delta] at one two
  have mo : Monotone (thresholdCDF ν) := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  refine ⟨zero,by linarith only [one,zero],by linarith only [one,two,zero],?_,mo,?_⟩
  · intro j; exact ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one⟩
  · intro j hj
    apply le_trans _ (mo hj)
    change ν.real {2}≤ν.real (Set.Iic 2); exact measureReal_mono (by simp)

theorem weighted_atoms (degree : V → ℕ) (d : ℝ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (positive : ∀ i,(ν i).real {0}=0) :
    let g := fun i => thresholdCDF (ν i)
    typedB degree d g=1-(∑ i,((degree i).descFactorial 2:ℝ)*(ν i).real {1})/(Fintype.card V*d) ∧
    typedK degree d g=(∑ i,((degree i).descFactorial 3:ℝ)*((ν i).real {2}-(ν i).real {1}))/(Fintype.card V*d) := by
  dsimp only
  constructor
  · unfold typedB; congr 1
    rw [Finset.sum_div]; apply sum_congr rfl; intro i _
    dsimp only
    rw [(atom_data _ (positive i)).2.1,←fac (degree i) 1,Nat.cast_mul]
    unfold weight; ring
  · unfold typedK; rw [Finset.sum_div]; apply sum_congr rfl; intro i _
    dsimp only
    rw [(atom_data _ (positive i)).2.2.1,←fac (degree i) 2,Nat.cast_mul]; unfold weight; ring

end GTAll.TypedMargin
