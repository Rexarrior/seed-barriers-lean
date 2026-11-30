import GTAll.PrescribedBrownianCutMinimum
namespace GTAll.Prescribed
open Filter Topology Set MeasureTheory ProbabilityTheory GTAll.Path

/-- The independence used for a compact future minimum follows from
ordinary finite-dimensional independence, for any index set. -/
theorem independent_future_of_finite_coordinates {Ω I X : Type*} [mΩ : MeasurableSpace Ω]
    [mX : MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → I → ℝ) (A : Ω → X) (bm : ∀ i,Measurable (fun ω => B ω i)) (am : Measurable A)
    (finite : ∀ E : Finset I,IndepFun (fun ω (i : E) => B ω i.val) A P) :
    IndepFun B A P := by
  classical
  let m (i : I) := MeasurableSpace.comap (fun ω => B ω i) inferInstance
  let M (E : Finset I) := ⨆ i : E,m i.val
  have part (E : Finset I) : Indep (M E) (MeasurableSpace.comap A mX) P := by
    have h := finite E
    change Indep (MeasurableSpace.comap (fun ω (i : E) => B ω i.val) MeasurableSpace.pi) _ P at h
    simpa only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def,M,m] using h
  have bound (E : Finset I) : M E≤mΩ := iSup_le (fun i => (bm i.val).comap_le)
  have mono : Monotone M := by
    intro E F incl
    apply iSup_le
    intro i
    exact le_iSup (fun j : F => m j.val) (⟨i.val,incl i.property⟩ : F)
  have id : (⨆ E : Finset I,M E)=⨆ i,m i := by
    apply le_antisymm
    · exact iSup_le (fun E => iSup_le (fun i : E => le_iSup m i.val))
    · apply iSup_le
      intro i
      exact (le_iSup (fun j : ({i}:Finset I) => m j.val) (⟨i,by simp⟩ : ({i}:Finset I))).trans
        (le_iSup M {i})
  have all := indep_iSup_of_monotone part bound am.comap_le mono
  rw [id] at all
  change Indep (MeasurableSpace.comap B MeasurableSpace.pi) _ P
  simpa only [MeasurableSpace.pi,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def,m] using all

/-- A continuous process with standard nondegenerate Gaussian marginals
and independent finite future-increment vectors has an atomless zero
barrier at positive starting height for every continuous deterministic
drift. This includes the parabolic drift of the window theorem. -/
theorem compact_gaussian_drift_avoids_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t)) (drift : ℝ → ℝ) {R : ℝ} (rp : 0<R)
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Icc 0 R) ∧ B 0 ω=0)
    (fc : ContinuousOn drift (Icc 0 R)) (start : 0<drift 0)
    (gauss : ∀ h∈Ioc 0 R,P.map (B h)=gaussianReal 0 h.toNNReal)
    (future : ∀ h∈Ioc 0 R,∀ (I : Type) [Fintype I] (t : I → ℝ), (∀ i,t i∈Icc h R) →
      IndepFun (fun ω i => B (t i) ω-B h ω) (B h) P) :
    P {ω | sInf ((fun t => B t ω+drift t) '' Icc 0 R)=0}=0 := by
  apply compact_zero_from_cut_nulls P (fun ω t => B t ω+drift t) rp
  · filter_upwards [paths] with ω good
    exact ⟨good.1.add fc,by simpa only [good.2,zero_add] using start⟩
  · intro k
    let h := R/((k:ℝ)+1)
    have den : 0<(k:ℝ)+1 := by positivity
    have hp : 0<h := div_pos rp den
    have hr : h≤R := (div_le_iff₀ den).mpr (by nlinarith only [mul_nonneg rp.le (Nat.cast_nonneg (α:=ℝ) k)])
    have sub : Icc h R ⊆ Icc 0 R := fun _ mem => ⟨hp.le.trans mem.1,mem.2⟩
    have ind := independent_future_of_finite_coordinates P
      (fun ω (q : ℕ×ℕ) => B (mesh hr q.1 q.2).val ω-B h ω) (B h)
      (fun _ => (bm _).sub (bm _)) (bm h)
      (fun E => future h ⟨hp,hr⟩ E (fun i => (mesh hr i.val.1 i.val.2).val) (fun i => (mesh hr i.val.1 i.val.2).property))
    exact no_atom_after_brownian_cut P B drift hr (fc.mono sub) (paths.mono fun _ ct => ct.1.mono sub)
      bm (ne_of_gt (Real.toNNReal_pos.mpr hp)) (gauss h ⟨hp,hr⟩) ind 0
end GTAll.Prescribed
