import GTAll.PrescribedBrownianPenalizedPath
import GTAll.PrescribedParabolicCutBounds
import GTAll.AnnealedGaussianTail
import GTAll.FiniteEventIndicatorLimit

namespace GTAll.Prescribed
open Set Filter Topology Real MeasureTheory ProbabilityTheory GTAll.Path GTAll.GaussianLimit

/-- The real infimum on the whole half-line agrees with the infimum of
one fixed countable family of original time evaluations, including the
unbounded-below convention. -/
theorem halfline_infimum_from_original_mesh (f : ℝ → ℝ) (ct : ContinuousOn f (Ici 0)) :
    sInf (f '' Ici 0)=⨅ q : ℕ×ℕ×ℕ,f (cutSampleTime 0 q) := by
  let samples (q : ℕ×ℕ×ℕ) := f (cutSampleTime 0 q)
  have inside (q : ℕ×ℕ×ℕ) : 0≤cutSampleTime 0 q := (mesh
    (le_add_of_nonneg_right (Nat.cast_nonneg q.1) : (0:ℝ)≤0+q.1) q.2.1 q.2.2).property.1
  have lower (a : ℝ) (h : ∀ q,a≤samples q) (t : ℝ) (ht : 0≤t) : a≤f t := by
    obtain ⟨N,big⟩ := exists_nat_ge t
    have right : t≤0+(N:ℝ) := by simpa only [zero_add] using big
    exact (mesh_tests_lower_bound (le_add_of_nonneg_right (Nat.cast_nonneg N) : (0:ℝ)≤0+N) f
      (ct.mono (fun _ h => h.1))).mp (fun q => h (N,q)) t ⟨ht,right⟩
  change sInf (f '' Ici 0)=sInf (range samples)
  by_cases bounded : BddBelow (range samples)
  · obtain ⟨a,ha⟩ := bounded
    have full : BddBelow (f '' Ici 0) := ⟨a,by
      rintro _ ⟨t,ht,rfl⟩
      exact lower a (fun q => ha (mem_range_self q)) t ht⟩
    apply le_antisymm
    · apply le_csInf (range_nonempty samples)
      rintro _ ⟨q,rfl⟩
      exact csInf_le full ⟨cutSampleTime 0 q,inside q,rfl⟩
    · apply le_csInf (nonempty_Ici.image f)
      rintro _ ⟨t,ht,rfl⟩
      exact lower _ (fun q => csInf_le ⟨a,ha⟩ (mem_range_self q)) t ht
  · have unbounded : ¬BddBelow (f '' Ici 0) := by
      intro full
      apply bounded
      apply full.mono
      rintro _ ⟨q,rfl⟩
      exact ⟨_,inside q,rfl⟩
    rw [Real.sInf_of_not_bddBelow unbounded,Real.sInf_of_not_bddBelow bounded]

/-- The probability on the right of the Brownian scaling identity in the
sequential proof converges at every real wall to the manuscript's Φ.
The law and the path are the original Brownian process. -/
theorem brownian_penalized_threshold_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0))
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P) (t : ℝ) :
    Tendsto (fun l : ℝ => P.real {ω | -t<sInf ((fun r => B r ω+l^(3/2:ℝ)*(r-1)^2/2) '' Ici 0)})
      atTop (𝓝 (standardCDF t)) := by
  let X (l r : ℝ) (ω : Ω) := B r ω+l^(3/2:ℝ)*(r-1)^2/2
  let V (l : ℝ) (ω : Ω) := ⨅ q : ℕ×ℕ×ℕ,X l (cutSampleTime 0 q) ω
  have vm (l : ℝ) : Measurable (V l) := Measurable.iInf (fun q => (bm _).add_const _)
  have exactMesh : ∀ᵐ ω ∂P,∀ l : ℝ,sInf ((fun r => X l r ω) '' Ici 0)=V l ω := by
    filter_upwards [ct] with ω path l
    apply halfline_infimum_from_original_mesh
    exact path.add (((continuous_const.mul ((continuous_id.sub (continuous_const (y:=(1:ℝ)))).pow 2)).div_const 2).continuousOn)
  have standard : P.map (B 1)=gaussianReal 0 1 := by simpa using law 1 zero_lt_one
  have zero : P ((B 1) ⁻¹' {-t})=0 := by
    rw [←Measure.map_apply (bm 1) (measurableSet_singleton _),standard]
    exact gaussianReal_absolutelyContinuous 0 (one_ne_zero) (measure_singleton _)
  have avoid : ∀ᵐ ω ∂P,B 1 ω≠-t := by rw [ae_iff]; simpa using zero
  let G := (B 1) ⁻¹' Ioi (-t)
  have gm : MeasurableSet G := (bm 1) measurableSet_Ioi
  have lim := original_brownian_penalized_minimum_limit P B bm ct law gauss future
  have eventLim := finite_event_probability_limit (atTop : Filter ℝ) gm
    (As:=fun l => {ω | -t<V l ω}) (fun l => measurableSet_lt measurable_const (vm l)) (by
      filter_upwards [exactMesh,lim,avoid] with ω matchMesh conv nz
      change Tendsto (fun l => sInf ((fun r => X l r ω) '' Ici 0)) atTop (𝓝 (B 1 ω)) at conv
      simp_rw [matchMesh] at conv
      rcases lt_or_gt_of_ne nz with neg|pos
      · filter_upwards [conv.eventually (gt_mem_nhds neg)] with l small
        exact iff_of_false (not_lt.mpr small.le) (not_lt.mpr neg.le)
      · filter_upwards [conv.eventually (lt_mem_nhds pos)] with l big
        exact iff_of_true big pos)
  have limitProb := (ENNReal.tendsto_toReal (measure_ne_top P G)).comp eventLim
  have id (l : ℝ) : P.real {ω | -t<sInf ((fun r => X l r ω) '' Ici 0)}=P.real {ω | -t<V l ω} :=
    measureReal_congr (exactMesh.mono (fun ω h => by change (-t<sInf ((fun r => X l r ω) '' Ici 0))=(-t<V l ω); rw [h l]))
  have value : P.real G=standardCDF t := by
    rw [show P.real G=(P.map (B 1)).real (Ioi (-t)) from
      (map_measureReal_apply (bm 1) measurableSet_Ioi).symm,standard]
    rw [measureReal_congr (Ioi_ae_eq_Ici' (gaussianReal_absolutelyContinuous 0 (one_ne_zero) (measure_singleton (-t))))]
    simpa using centered_gaussian_tail zero_lt_one t
  change Tendsto (fun l => P.real {ω | -t<sInf ((fun r => X l r ω) '' Ici 0)}) atTop _
  simp_rw [id]
  exact value ▸ limitProb
end GTAll.Prescribed
