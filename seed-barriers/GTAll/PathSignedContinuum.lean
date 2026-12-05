import GTAll.PathMesh

namespace GTAll.Path

open Filter Finset
open scoped Topology Classical
variable {ι : Type*} [Fintype ι] {l r : ℝ}

/-- The deterministic signed-process bound on the entire continuum, with constant four. -/
theorem signed_continuum (h : l≤r) (f : ι → Time l r → ℝ)
    (hz : ∀ i,f i (start h)=0) (mono : ∀ i,Monotone (f i))
    (rc : ∀ i t,ContinuousWithinAt (f i) (Set.Ici t) t) :
    average (fun b : Signs ι => (⨆ t, |∑ i,sign (b i)*f i t|)^2) ≤ 4*∑ i,(f i (finish h))^2 := by
  let Y (b : Signs ι) (t : Time l r) := ∑ i,sign (b i)*f i t
  have bd (b : Signs ι) : BddAbove (Set.range (fun t => |Y b t|)) := by
    refine ⟨∑ i,f i (finish h),?_⟩
    rintro _ ⟨t,rfl⟩
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro i _
    have p : 0≤f i t := hz i ▸ mono i (show start h≤t from t.property.1)
    have q := mono i (show t≤finish h from t.property.2)
    cases hb : b i <;> simp [sign,p,abs_of_nonneg p,q]
  have lim (b : Signs ι) := mesh_sup h (Y b) (bd b) (fun t _ hv =>
    tendsto_finset_sum _ (fun i _ => tendsto_const_nhds.mul ((rc i t).tendsto.comp hv)))
  have bound (n : ℕ) := signed_grid (fun i k => f i (mesh h n k)) (n+1)
    (fun i => by simp [mesh_zero,hz])
    (fun i k _ => mono i (mesh_mono h n (Nat.le_succ k)))
  apply le_of_tendsto' ((tendsto_const_nhds (x:=((Fintype.card (Signs ι):ℝ)⁻¹))).mul
    (tendsto_finset_sum univ (fun b _ => (lim b).pow 2)))
  intro n; simpa only [mesh_last] using bound n

end GTAll.Path
