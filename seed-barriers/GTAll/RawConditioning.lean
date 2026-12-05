import GTAll.RawInnovations

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Finset Set GTAll.Enumeration
open scoped Classical
set_option autoImplicit false

/-- Project an initial segment out of the full independent innovation array. -/
theorem innovations_prefix {m k : ℕ} (h : m≤k) :
    MeasurePreserving (fun z : Fin k → ℝ => fun i : Fin m => z (Fin.castLE h i))
      (clockProduct k) (clockProduct m) := by
  let P := clockProduct k
  have evalLaw (i : Fin k) : MeasurePreserving (Function.eval i) P lifetime := coordinate_law _ i
  have indep : iIndepFun (fun (i : Fin k) (w : Fin k → ℝ) => w i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (evalLaw i).aemeasurable)).mpr
    simp_rw [fun i => (evalLaw i).map_eq]; exact Measure.map_id
  have sub := iIndepFun.precomp (g:=Fin.castLE h) (fun a b eq => Fin.ext (congrArg (fun x : Fin k => x.val) eq)) indep
  have q := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin m => (evalLaw (Fin.castLE h i)).aemeasurable)).mp sub
  simp_rw [fun i => (evalLaw i).map_eq] at q
  exact ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply _),q⟩

/-- Conditional raw-clock probabilities for any joint matching and innovation
    event equal the original innovation marginal times the uniform simple law. -/
theorem product_conditioning {Ω X A : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    [Fintype X] [Nonempty X] [DiscreteMeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Measure A) [IsProbabilityMeasure W]
    (J : Ω → A × X) (law : MeasurePreserving J P (W.prod (PMF.uniformOfFintype X).toMeasure))
    (H : Finset X) (non : H.Nonempty) (D : Set (A × X)) (md : MeasurableSet D) :
    P.real (J ⁻¹' (D ∩ (Set.univ ×ˢ (H:Set X))))/P.real (J ⁻¹' (Set.univ ×ˢ (H:Set X)))=
      (W.prod (PMF.uniformOfFinset H non).toMeasure).real D := by
  classical
  let U := (PMF.uniformOfFintype X).toMeasure
  let S := (PMF.uniformOfFinset H non).toMeasure
  have hh : MeasurableSet (Set.univ ×ˢ (H:Set X) : Set (A × X)) := MeasurableSet.univ.prod MeasurableSet.of_discrete
  rw [law.measureReal_preimage (md.inter hh).nullMeasurableSet,law.measureReal_preimage hh.nullMeasurableSet,
    measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
  have slices (ν : Measure X) [IsProbabilityMeasure ν] (B : Set (A × X)) (hb : MeasurableSet B) :
      (W.prod ν).real B=∫ a,ν.real {x | (a,x)∈B} ∂W := by
    rw [←integral_indicator_one hb]
    apply (integral_prod (B.indicator (1 : A × X → ℝ)) ((integrable_const (μ:=W.prod ν) (1:ℝ)).indicator hb)).trans
    apply integral_congr_ae; apply Filter.Eventually.of_forall; intro a
    exact integral_indicator_one (hb.preimage (measurable_const.prodMk measurable_id : Measurable (fun x : X => (a,x))))
  rw [slices U _ (md.inter hh),slices S _ md,←integral_div]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro a
  simpa [U,S] using finite_conditioned H non {x | (a,x)∈D}
end GTAll.Clocks
