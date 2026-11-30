import GTAll.ClockDistinct
import GTAll.AnnealedCDFContinuity
namespace GTAll.Prescribed
open Set MeasureTheory ProbabilityTheory

/-- A measurable future minimum shifted by an independent atomless
anchor has no atom. The future functional itself may have atoms. -/
theorem independent_shift_avoids_point {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y X : Ω → ℝ) (ym : Measurable Y) (xm : Measurable X)
    (indep : IndepFun Y X P) (atoms : ∀ u : ℝ,P.map X {u}=0) (u : ℝ) :
    P {z | X z+Y z=u}=0 := by
  let E := {w : ℝ×ℝ | w.2+w.1=u}
  have em : MeasurableSet E := measurableSet_eq_fun (measurable_snd.add measurable_fst) measurable_const
  have sec (y : ℝ) : Prod.mk y ⁻¹' E={u-y} := by
    ext x
    change x+y=u ↔ x=u-y
    constructor <;> intro h <;> linarith only [h]
  have null : ((P.map Y).prod (P.map X)) E=0 :=
    Measure.measure_prod_null_of_ae_null em (.of_forall (fun y => by change P.map X (Prod.mk y ⁻¹' E)=0; rw [sec]; exact atoms _))
  have eq := (indepFun_iff_map_prod_eq_prod_map_map ym.aemeasurable xm.aemeasurable).mp indep
  rw [←eq,Measure.map_apply (ym.prodMk xm) em] at null
  exact null

/-- At every strictly positive Brownian observation time, the Gaussian
anchor pays the singleton test directly from its density. -/
theorem gaussian_anchor_avoids_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y X : Ω → ℝ) (ym : Measurable Y) (xm : Measurable X)
    (indep : IndepFun Y X P) {v : NNReal} (vp : v≠0) (law : P.map X=gaussianReal 0 v) (u : ℝ) :
    P {z | X z+Y z=u}=0 := by
  apply independent_shift_avoids_point P Y X ym xm indep _ u
  intro y
  rw [law]
  exact gaussianReal_absolutelyContinuous 0 vp (measure_singleton y)
end GTAll.Prescribed
