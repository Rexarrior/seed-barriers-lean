import GTAll.PrescribedGlobalAttainment
import GTAll.PathMesh
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory GTAll.Path

/-- A weak barrier on a compact time interval can be tested on the
manuscript's countable deterministic meshes for each continuous path. -/
theorem mesh_tests_lower_bound {l r a : ℝ} (lr : l≤r) (f : ℝ → ℝ)
    (ct : ContinuousOn f (Icc l r)) :
    (∀ q : ℕ×ℕ,a≤f (mesh lr q.1 q.2).val) ↔ ∀ t∈Icc l r,a≤f t := by
  constructor
  · intro check t ht
    obtain ⟨k,_,lim⟩ := mesh_approx lr (⟨t,ht⟩ : Time l r)
    have conv : Tendsto (fun n => f (mesh lr n (k n)).val) atTop (𝓝 (f t)) :=
      (continuousOn_iff_continuous_restrict.mp ct).continuousAt.tendsto.comp (lim.mono_right nhdsWithin_le_nhds)
    exact ge_of_tendsto' conv (fun n => check (n,k n))
  · intro check q
    exact check _ (mesh lr q.1 q.2).property

noncomputable def cutSampleTime (T : ℝ) (q : ℕ×ℕ×ℕ) : ℝ :=
  (mesh (le_add_of_nonneg_right (Nat.cast_nonneg q.1) : T≤T+(q.1:ℝ)) q.2.1 q.2.2).val

/-- A single positive probability for a lower bound on all future increments
with their parabolic drift. This event belongs to the sigma-field of the
increments after T and contains no information about the anchor B(T). -/
theorem future_parabolic_buffer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (T ℓ : ℝ) (tp : 0≤T)
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0) ∧
      Tendsto (fun t => B t ω/t^2) atTop (𝓝 0)) :
    let R (ω : Ω) (q : ℕ×ℕ×ℕ) := B (cutSampleTime T q) ω-B T ω
    let gate (k : ℕ) := {f : ℕ×ℕ×ℕ → ℝ | ∀ q,-(k:ℝ)≤f q-ℓ*cutSampleTime T q+(cutSampleTime T q)^2/2}
    ∃ k : ℕ,MeasurableSet (gate k) ∧ 0<P.real (R ⁻¹' gate k) ∧
      ∀ᵐ ω ∂P,ω∈R ⁻¹' gate k → ∀ t∈Ici T,-(k:ℝ)≤B t ω-B T ω-ℓ*t+t^2/2 := by
  intro R gate
  have measurable (k : ℕ) : MeasurableSet (gate k) := by
    simp only [gate,Set.setOf_forall]
    exact MeasurableSet.iInter (fun q => measurableSet_le measurable_const (((measurable_pi_apply q).sub_const _).add_const _))
  have cover : (⋃ k : ℕ,R ⁻¹' gate k)=ᵐ[P] univ := by
    filter_upwards [paths] with ω path
    apply propext
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    obtain ⟨_,u,_,least,_,_⟩ := global_parabolic_minimum_attained (fun t => B t ω) 0 ℓ path.1 path.2
    obtain ⟨k,hk⟩ := exists_nat_ge (B T ω-(B u ω-ℓ*u+u^2/2))
    refine mem_iUnion.mpr ⟨k,?_⟩
    intro q
    let t := cutSampleTime T q
    have ht : T≤t := (mesh (le_add_of_nonneg_right (Nat.cast_nonneg q.1) : T≤T+(q.1:ℝ)) q.2.1 q.2.2).property.1
    have bound := least t (tp.trans ht)
    change -(k:ℝ)≤B t ω-B T ω-ℓ*t+t^2/2
    linarith only [hk,bound]
  have somePos : ∃ k,0<P.real (R ⁻¹' gate k) := by
    by_contra! no
    have zero (k : ℕ) : P (R ⁻¹' gate k)=0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (no k) measureReal_nonneg)
    have null := measure_iUnion_null zero
    rw [measure_congr cover,measure_univ] at null
    exact one_ne_zero null
  obtain ⟨k,positive⟩ := somePos
  refine ⟨k,measurable k,positive,?_⟩
  filter_upwards [paths] with ω path
  intro good t ht
  obtain ⟨N,hN⟩ := exists_nat_ge (t-T)
  have right : t≤T+(N:ℝ) := by linarith only [hN]
  let f (s : ℝ) := B s ω-B T ω-ℓ*s+s^2/2
  have cc : ContinuousOn f (Icc T (T+(N:ℝ))) :=
    (((path.1.mono (fun _ h => tp.trans h.1)).sub continuousOn_const).sub
      (continuous_const.mul continuous_id).continuousOn).add ((continuous_id.pow 2).div_const 2).continuousOn
  exact (mesh_tests_lower_bound (le_add_of_nonneg_right (Nat.cast_nonneg N)) f cc).mp
    (fun q => good (N,q)) t ⟨ht,right⟩
end GTAll.Prescribed
