import GTAll.ConvergeBothPowers

namespace GTAll.Quenched
open Filter Topology Set MeasureTheory

/-- On the disjoint union of the changing finite-graph probability spaces,
an eventual statement means the probability of its failure tends to zero. -/
noncomputable def environmentFilter {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] : Filter (Σ n,Ω n) where
  sets := {s | Tendsto (fun n => (P n).real {x | (⟨n,x⟩ : Sigma Ω)∉s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t small incl
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ small
    exact .of_forall (fun n => measureReal_mono (fun x hx hs => hx (incl hs)))
  inter_sets := by
    intro s t a b
    have lim := a.add b
    rw [zero_add] at lim
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ lim
    apply Eventually.of_forall
    intro n
    have eq : {x : Ω n | (⟨n,x⟩ : Sigma Ω)∉s∩t}={x | (⟨n,x⟩ : Sigma Ω)∉s}∪{x | (⟨n,x⟩ : Sigma Ω)∉t} := by
      ext x; simp only [mem_setOf_eq,mem_inter_iff,mem_union]; tauto
    rw [eq]; exact measureReal_union_le _ _

theorem environment_index_tendsto {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] :
    Tendsto (Sigma.fst : (Σ n,Ω n) → ℕ) (environmentFilter P) atTop := by
  apply tendsto_atTop.mpr
  intro k
  change Tendsto (fun n => (P n).real {x : Ω n | ¬ k≤n}) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n h
  simp [h]

/-- This characterization is the printed convergence in probability on
the varying original environments, in either direction. -/
theorem environment_limit_iff {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] (f : (Σ n,Ω n) → ℝ) (a : ℝ) :
    Tendsto f (environmentFilter P) (𝓝 a) ↔
      ∀ ε : ℝ,0<ε → Tendsto (fun n => (P n).real {x | ε≤|f ⟨n,x⟩-a|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  have eq (ε : ℝ) (n : ℕ) : {x : Ω n | ¬dist (f ⟨n,x⟩) a<ε}={x | ε≤|f ⟨n,x⟩-a|} := by
    ext x; simp [Real.dist_eq]
  constructor
  · intro h ε ep
    have t := h ε ep
    change Tendsto (fun n => (P n).real {x | ¬dist (f ⟨n,x⟩) a<ε}) atTop (𝓝 0) at t
    simpa only [eq] using t
  · intro h ε ep
    change Tendsto (fun n => (P n).real {x | ¬dist (f ⟨n,x⟩) a<ε}) atTop (𝓝 0)
    simpa only [eq] using h ε ep

end GTAll.Quenched
