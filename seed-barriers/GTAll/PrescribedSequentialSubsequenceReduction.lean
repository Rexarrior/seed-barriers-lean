import GTAll.PrescribedWindowMovingCDF
namespace GTAll.Prescribed
open Set Filter Topology
open Classical

/-- Pasting rows along an increasing population subsequence preserves
a limit. Only the retained rows need satisfy the limit there. This works
for real-valued limits as well as for divergence to infinity. -/
theorem pasted_population_limit {T : Type*} (L : Filter T) (φ : ℕ → ℕ) (inc : StrictMono φ)
    (x filler : ℕ → T) (keep : Tendsto (x ∘ φ) atTop L) (rest : Tendsto filler atTop L) :
    Tendsto (fun n => if n∈range φ then x n else filler n) atTop L := by
  classical
  apply Filter.tendsto_def.mpr
  intro A hA
  obtain ⟨N,above⟩ := eventually_atTop.mp (keep hA)
  filter_upwards [eventually_ge_atTop (φ N),rest hA] with n large good
  by_cases present : n∈range φ
  · obtain ⟨i,rfl⟩ := present
    simpa only [mem_preimage,if_pos (mem_range_self i)] using above i (inc.le_iff_le.mp large)
  · simpa only [mem_preimage,if_neg present] using good

/-- A lower bound on the slope leaves exactly a finite converging
subsequence or a subsequence diverging to positive infinity. The error
can be the supremum over the legal budgets. The two inputs refer to the
same original rows at the displayed population subsequences. -/
theorem lower_bounded_sequential_error (l e : ℕ → ℝ) (L : ℝ) (lower : ∀ᶠ n in atTop,L≤l n)
    (finite : ∀ (φ : ℕ → ℕ),StrictMono φ → ∀ x : ℝ,Tendsto (l ∘ φ) atTop (𝓝 x) →
      Tendsto (e ∘ φ) atTop (𝓝 0))
    (infinite : ∀ (φ : ℕ → ℕ),StrictMono φ → Tendsto (l ∘ φ) atTop atTop →
      Tendsto (e ∘ φ) atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  by_contra no
  have bad : ∃ᶠ n in atTop,¬dist (e n) 0<ε := not_eventually.mp no
  obtain ⟨φ,strict,violates⟩ := extraction_of_frequently_atTop bad
  have impossible (ψ : ℕ → ℕ) (close : Tendsto (e ∘ φ ∘ ψ) atTop (𝓝 0)) : False := by
    obtain ⟨k,hk⟩ := ((Metric.tendsto_nhds.mp close) ε ep).exists
    exact violates (ψ k) hk
  by_cases bounded : ∃ U : ℝ,∃ᶠ k in atTop,l (φ k)≤U
  · obtain ⟨U,hU⟩ := bounded
    have inBox : ∃ᶠ k in atTop,l (φ k)∈Icc L U := (hU.and_eventually (strict.tendsto_atTop.eventually lower)).mono
      (fun _ h => ⟨h.2,h.1⟩)
    obtain ⟨v,_,ψ,mono,converges⟩ := isCompact_Icc.tendsto_subseq' inBox
    exact impossible ψ (finite (φ ∘ ψ) (strict.comp mono) v converges)
  · have grow : Tendsto (l ∘ φ) atTop atTop := tendsto_atTop.mpr (fun u =>
      (not_frequently.mp (fun h => bounded ⟨u,h⟩)).mono (fun k h => (lt_of_not_ge h).le))
    exact impossible id (infinite φ strict grow)
end GTAll.Prescribed
