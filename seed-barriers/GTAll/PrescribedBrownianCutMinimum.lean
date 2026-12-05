import GTAll.PrescribedPositiveStartMinimum
import GTAll.PathMesh
namespace GTAll.Prescribed
open Set Filter Topology MeasureTheory ProbabilityTheory GTAll.Path

/-- The true compact minimum equals the independent cut height plus
a measurable infimum of countably many future increments. -/
theorem shifted_minimum_from_countable_mesh {l r : ℝ} (h : l≤r)
    (f : ℝ → ℝ) (cont : ContinuousOn f (Icc l r)) (a : ℝ) :
    sInf ((fun t => a+f t) '' Icc l r)=a+⨅ q : ℕ×ℕ,f (mesh h q.1 q.2).val := by
  obtain ⟨z,hz,mn⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr h) cont
  let F (q : ℕ×ℕ) := f (mesh h q.1 q.2).val
  have bd : BddBelow (range F) := ⟨f z,by rintro _ ⟨q,rfl⟩; exact mn (mesh h q.1 q.2).property⟩
  have lower : f z≤⨅ q,F q := le_ciInf (fun q => mn (mesh h q.1 q.2).property)
  let t : Time l r := ⟨z,hz⟩
  obtain ⟨k,_,lim⟩ := mesh_approx h t
  have actual : Tendsto (fun n => F (n,k n)) atTop (𝓝 (f z)) :=
    (continuousOn_iff_continuous_restrict.mp cont).continuousAt.tendsto.comp (lim.mono_right nhdsWithin_le_nhds)
  have upper : (⨅ q,F q)≤f z := ge_of_tendsto' actual (fun n => ciInf_le bd (n,k n))
  have least : IsLeast ((fun t => a+f t) '' Icc l r) (a+f z) := by
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact add_le_add_left (mn hv) a
  exact least.csInf_eq.trans (congrArg (fun v => a+v) (le_antisymm lower upper))

/-- Independence is required only of the ordinary observation at l and
the countable original future-increment coordinates. The minimizing
time, the minimum, and their independence are never input assumptions. -/
theorem no_atom_after_brownian_cut {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ) (drift : ℝ → ℝ) {l r : ℝ} (h : l≤r) (continuousDrift : ContinuousOn drift (Icc l r))
    (paths : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Icc l r)) (bm : ∀ t,Measurable (B t))
    {v : NNReal} (vp : v≠0) (law : P.map (B l)=gaussianReal 0 v)
    (indep : IndepFun (fun ω (q : ℕ×ℕ) => B (mesh h q.1 q.2).val ω-B l ω) (B l) P) (x : ℝ) :
    P {ω | sInf ((fun t => B t ω+drift t) '' Icc l r)=x}=0 := by
  let S (ω : Ω) (q : ℕ×ℕ) := B (mesh h q.1 q.2).val ω-B l ω
  let G (s : ℕ×ℕ → ℝ) := ⨅ q,s q+drift (mesh h q.1 q.2).val
  have gm : Measurable G := Measurable.iInf (fun q => (measurable_pi_apply q).add_const _)
  have sm : Measurable S := measurable_pi_lambda _ (fun q => (bm _).sub (bm _))
  have ind : IndepFun (fun ω => G (S ω)) (B l) P := by
    exact indep.comp gm measurable_id
  have null := gaussian_anchor_avoids_shift P (fun ω => G (S ω)) (B l) (gm.comp sm) (bm l) ind vp law x
  have good : ∀ᵐ ω ∂P,sInf ((fun t => B t ω+drift t) '' Icc l r)≠x := by
    have notHit : ∀ᵐ ω ∂P,B l ω+G (S ω)≠x := by
      rw [ae_iff]; simpa only [not_not] using null
    filter_upwards [paths,notHit] with ω cont nx
    let f (t : ℝ) := B t ω-B l ω+drift t
    have cf : ContinuousOn f (Icc l r) := (cont.sub continuousOn_const).add continuousDrift
    have id : (fun t => B t ω+drift t)=(fun t => B l ω+f t) := funext (fun t => by dsimp only [f]; ring)
    rw [id,shifted_minimum_from_countable_mesh h f cf (B l ω)]
    exact nx
  simpa only [not_not] using ae_iff.mp good
end GTAll.Prescribed
