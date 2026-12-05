import GTAll.ClockMean
import Mathlib.Data.Fin.Tuple.Sort

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set

/-- A single original clock has no atoms. -/
theorem lifetime_singleton (x : ℝ) : lifetime {x}=0 := by
  unfold lifetime expMeasure gammaMeasure
  rw [withDensity_apply _ (measurableSet_singleton _)]
  simp

/-- Original exponential times are strictly positive almost surely, including at time zero. -/
theorem clocks_positive (n : ℕ) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin n => lifetime),∀ i,0<w i := by
  have cdf := exponentialCDFReal_eq (r:=1) zero_lt_one 0
  have zero : lifetime (Iic 0)=0 := (measureReal_eq_zero_iff).mp (by
    rw [←cdf_eq_real]; simpa [lifetime,exponentialCDFReal] using cdf)
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  have coord := coordinate_law (fun _ : Fin n => lifetime) i
  simpa [not_lt] using (show (Measure.pi (fun _ : Fin n => lifetime)) ((Function.eval i) ⁻¹' Iic 0)=0 by
    rw [←Measure.map_apply coord.measurable measurableSet_Iic,coord.map_eq,zero])

/-- With probability one all original clock times are pairwise distinct. -/
theorem clocks_injective (n : ℕ) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin n => lifetime),Function.Injective w := by
  let P := Measure.pi (fun _ : Fin n => lifetime)
  let X := fun (i : Fin n) (w : Fin n → ℝ) => w i
  have mp (i : Fin n) : MeasurePreserving (X i) P lifetime := coordinate_law _ i
  have ind : iIndepFun X P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mp i).measurable.aemeasurable)).mpr
    simp_rw [fun i => (mp i).map_eq]
    exact Measure.map_id
  have two (i j : Fin n) (hij : i≠j) : ∀ᵐ w ∂P,X i w≠X j w := by
    have eq := (indepFun_iff_map_prod_eq_prod_map_map (mp i).measurable.aemeasurable
      (mp j).measurable.aemeasurable).mp (ind.indepFun hij)
    rw [(mp i).map_eq,(mp j).map_eq] at eq
    let D := {v : ℝ × ℝ | v.1=v.2}
    have hm : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have nul : (lifetime.prod lifetime) D=0 := by
      rw [Measure.prod_apply hm]
      have e (x : ℝ) : Prod.mk x ⁻¹' D={x} := by ext y; simp [D,eq_comm]
      simp_rw [e,lifetime_singleton]; simp
    rw [ae_iff]
    simp only [not_not] 
    change P ((fun w => (X i w,X j w)) ⁻¹' D)=0
    rw [← Measure.map_apply ((mp i).measurable.prodMk (mp j).measurable) hm,eq,nul]
  filter_upwards [ae_all_iff.mpr (fun i : Fin n => ae_all_iff.mpr (fun j : Fin n =>
    if h : i=j then Filter.Eventually.of_forall (fun _ => fun _ => h)
    else (two i j h).mono (fun _ ne eq => (ne eq).elim)))] with w h
  exact fun i j => h i j

/-- Reindexing the entire array by any deterministic permutation preserves
    the joint original-clock law. -/
theorem clock_exchangeable (n : ℕ) (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun w : Fin n → ℝ => w ∘ p)
      (Measure.pi (fun _ : Fin n => lifetime)) (Measure.pi (fun _ : Fin n => lifetime)) := by
  convert measurePreserving_piCongrLeft (fun _ : Fin n => lifetime) p.symm using 1
  funext w i
  simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]

end GTAll.Clocks
