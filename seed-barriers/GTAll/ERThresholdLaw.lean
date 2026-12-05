import GTAll.ERRandomSeeds
import GTAll.ERReference

namespace GTAll.ERCenter

open Set MeasureTheory ProbabilityTheory GTAll.Rows

theorem cdf_step (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ) :
    delta (thresholdCDF ν) k=ν.real {k+1} := by
  have eq : Iic (k+1)=Iic k ∪ {k+1} := by ext j; simp only [mem_Iic,mem_union,mem_singleton_iff]; omega
  have dis : Disjoint (Iic k) ({k+1} : Set ℕ) := by simp
  dsimp [delta,thresholdCDF]
  rw [eq,measureReal_union dis (measurableSet_singleton _)]
  ring

theorem threshold_law_of_atoms {c q d : ℝ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (positive : ν.real {0}=0) (one : ν.real {1}=(1-c/d)/d) (two : q≤ν.real {2}) :
    ThresholdLaw c q d (thresholdCDF ν) ∧
    s (thresholdCDF ν)=ν.real {2}-ν.real {1} ∧
    third (thresholdCDF ν)=ν.real {3}-2*ν.real {2}+ν.real {1} ∧
    fourth (thresholdCDF ν)=ν.real {4}-3*ν.real {3}+3*ν.real {2}-ν.real {1} := by
  have mass := first_four (thresholdCDF ν) (fun j => ν.real {j}) (cdf_step ν)
  have z : thresholdCDF ν 0=0 := by simpa [thresholdCDF,show Iic (0:ℕ)={0} by ext k; simp] using positive
  refine ⟨⟨fun j => ⟨measureReal_nonneg,?_⟩,z,?_,?_⟩,mass.2⟩
  · simpa [thresholdCDF] using (measureReal_mono (μ:=ν) (subset_univ (Iic j)))
  · simpa [delta,z,one] using mass.1
  · exact two.trans_eq (cdf_step ν 1).symm

theorem poisson_crossing_real (ν : Measure ℕ) [IsProbabilityMeasure ν] (x : NNReal) :
    response (thresholdCDF ν) x=(ν.prod (poissonMeasure x)).real {w | w.1≤w.2} := by
  have support (k : ℕ) : |thresholdCDF ν k|≤1 := by
    rw [abs_of_nonneg (show 0≤thresholdCDF ν k from measureReal_nonneg)]
    simpa [thresholdCDF] using measureReal_mono (μ:=ν) (subset_univ (Iic k))
  rw [response_integral support,measureReal_def,Measure.prod_apply_symm MeasurableSet.of_discrete]
  exact integral_toReal (measurable_of_countable _).aemeasurable (.of_forall fun k => measure_lt_top _ _)

end GTAll.ERCenter
