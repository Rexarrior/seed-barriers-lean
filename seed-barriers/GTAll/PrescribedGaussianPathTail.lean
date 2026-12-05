import GTAll.PrescribedContinuousReflection
namespace GTAll.Prescribed
open Set Real MeasureTheory ProbabilityTheory

theorem negative_centered_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (xm : Measurable X) (v : NNReal) (law : P.map X=gaussianReal 0 v) :
    P.map (fun ω => -X ω)=gaussianReal 0 v := by
  have id : (fun ω => -X ω)=(fun y : ℝ => (-1:ℝ)*y) ∘ X := by funext ω; simp
  rw [id,←Measure.map_map (show Measurable (fun y : ℝ => (-1:ℝ)*y) from measurable_const.mul measurable_id) xm,law,gaussianReal_map_const_mul]
  simp

/-- The absolute supremum on the entire compact time interval has
the Gaussian reflection tail, using only deterministic-time Gaussian
laws and independence. -/
theorem gaussian_continuum_absolute_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t)) {T a : ℝ}
    (tp : 0<T) (ap : 0<a) (law : P.map (B T)=gaussianReal 0 T.toNNReal)
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Icc 0 T))
    (gauss : ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P) :
    P.real {ω | ∃ t∈Icc 0 T,a < |B t ω|}≤4*exp (-(a^2)/(2*T)) := by
  let N (t : ℝ) (ω : Ω) := -B t ω
  have nm t : Measurable (N t) := (bm t).neg
  have inc t : (fun ω => N T ω-N t ω)=(fun ω => -(B T ω-B t ω)) := funext (fun ω => by dsimp only [N]; ring)
  have negatif := continuous_reflection_upper P N nm tp.le (ct.mono fun _ h => h.neg)
    (fun t ht => by rw [inc]; exact negative_centered_gaussian P _ ((bm T).sub (bm t)) _ (gauss t ht))
    (fun t ht I _ s bound => by
      rw [inc]
      exact (future t ht I s bound).comp (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).neg)) measurable_neg) a
  have positif := continuous_reflection_upper P B bm tp.le ct gauss future a
  have endpoint (X : Ω → ℝ) (hx : P.map X=gaussianReal 0 T.toNNReal) :
      P.real {ω | a<X ω}≤exp (-(a^2)/(2*T)) := by
    let θ := a/T
    have mg := mgf_gaussianReal hx θ
    rw [zero_mul,zero_add,Real.coe_toNNReal T tp.le] at mg
    have inte : Integrable (fun ω => exp (θ*X ω)) P := by
      by_contra bad
      rw [show mgf X P θ=0 from integral_undef bad] at mg
      exact (exp_pos _).ne' mg.symm
    have h := measure_ge_le_exp_mul_mgf a (div_nonneg ap.le tp.le) inte
    rw [mg,←exp_add] at h
    have eq : -θ*a+T*θ^2/2=-(a^2)/(2*T) := by dsimp only [θ]; field_simp; ring
    rw [eq] at h
    exact (measureReal_mono (μ:=P) (show {ω | a<X ω} ⊆ {ω | a≤X ω} from fun ω hh => (show a<X ω from hh).le)).trans h
  have union : {ω | ∃ t∈Icc 0 T,a < |B t ω|} ⊆
      {ω | ∃ t∈Icc 0 T,a<B t ω} ∪ {ω | ∃ t∈Icc 0 T,a<N t ω} := by
    rintro ω ⟨t,ht,cross⟩
    by_cases sign : 0≤B t ω
    · exact Or.inl ⟨t,ht,by simpa only [abs_of_nonneg sign] using cross⟩
    · exact Or.inr ⟨t,ht,by simpa only [abs_of_neg (lt_of_not_ge sign),N] using cross⟩
  have bnd := (measureReal_mono (μ:=P) union).trans (measureReal_union_le _ _)
  linarith only [bnd,positif,negatif,endpoint (B T) law,endpoint (N T) (negative_centered_gaussian P _ (bm T) _ law)]
end GTAll.Prescribed
