import GTAll.ReferenceOriginalRemovedCubic
import GTAll.AnnealedPermutationBudgets

namespace GTAll.Quenched
open MeasureTheory Filter Set Finset Topology GTAll.Clocks GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter
open scoped Classical

local instance orderSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance orderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
local instance finiteSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance finiteSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

noncomputable def environmentWithOrder (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) (n : ℕ) :=
  (referenceEnvironmentLaw ν μ n).prod (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure

instance (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)] (n : ℕ) :
    IsProbabilityMeasure (environmentWithOrder ν μ n) := by unfold environmentWithOrder; infer_instance

/-- All original convergence-in-probability conclusions about the graph and
labels lift unchanged when adding the actual independent order of the vertices. -/
theorem environment_order_projection (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)] :
    Tendsto (fun i : (n : ℕ) × (ReferenceInput n × Equiv.Perm (Fin n)) => (⟨i.1,i.2.1⟩ : EnvironmentPoint))
      (environmentFilter (environmentWithOrder ν μ)) (environmentFilter (referenceEnvironmentLaw ν μ)) := by
  intro S h
  change Tendsto (fun n => (referenceEnvironmentLaw ν μ n).real {z | (⟨n,z⟩ : EnvironmentPoint)∉S}) atTop (𝓝 0) at h
  apply h.congr
  intro n
  change _=(environmentWithOrder ν μ n).real {z | (⟨n,z.1⟩ : EnvironmentPoint)∉S}
  rw [show {z : ReferenceInput n × Equiv.Perm (Fin n) | (⟨n,z.1⟩ : EnvironmentPoint)∉S}=
      {z | (⟨n,z⟩ : EnvironmentPoint)∉S} ×ˢ Set.univ by ext z; simp]
  simp only [environmentWithOrder,measureReal_prod_prod,measureReal_univ_eq_one,mul_one]

/-- Losing the seeded ordinary components costs o_P(nd²) on the joint graph,
labels and independent permutation, for a budget selected after observing the
ordinary environment. The exact original prefix law is used in every fibre. -/
theorem permuted_removed_cubic_vanishes {d : ℕ → ℝ} {c qmin K : ℝ} (cp : 0<c) (qp : 0<qmin) (Kn : 0≤K)
    (pos : ∀ᶠ n in atTop,0<d n)
    (low : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (high : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (k : ∀ n,∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ n r H,k n r H≤n) :
    let P := referenceEnvironmentLaw ν μ
    let H (n : ℕ) (z : ReferenceInput n) := (graph z.2).induce {v | z.1 v=1}
    let b (i : EnvironmentPoint) := k i.1 i.2.1 (H i.1 i.2)
    let S (i : EnvironmentPoint) (π : Equiv.Perm (Fin i.1)) :=
      imageSet (prefixTemplate (⟨b i,Nat.lt_succ_of_le (kn _ _ _)⟩ : Fin (i.1+1))) π
    let T (i : EnvironmentPoint) (π : Equiv.Perm (Fin i.1)) :=
      ∑ v : (H i.1 i.2).ConnectedComponent,if S i π∈seedHit (ordinaryBlock i.2.1 (H i.1 i.2) v)
        then ((ordinaryBlock i.2.1 (H i.1 i.2) v).card:ℝ)^3 else 0
    (∀ᶠ i : EnvironmentPoint in environmentFilter P,(b i:ℝ)≤K*i.1/(d i.1)^4) →
    Tendsto (fun i : (n : ℕ) × (ReferenceInput n × Equiv.Perm (Fin n)) =>
      T ⟨i.1,i.2.1⟩ i.2.2/((i.1:ℝ)*(d i.1)^2))
      (environmentFilter (environmentWithOrder ν μ)) (𝓝 0) := by
  intro P H b S T budget
  apply (environment_limit_iff _ _ 0).mpr
  intro ε ep
  have removed := adaptive_seeded_cubic_vanishes cp qp Kn pos low high ν μ label edge two k kn budget ε ep
  apply removed.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),pos] with n nz dp
  let O := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  let E := {z : ReferenceInput n × Equiv.Perm (Fin n) | ε≤|T ⟨n,z.1⟩ z.2/((n:ℝ)*(d n)^2)-0|}
  let hit (z : ReferenceInput n) := {θ : Finset (Fin n) | ε*n*(d n)^2≤
    ∑ v : (H n z).ConnectedComponent,if θ∈seedHit (ordinaryBlock z.1 (H n z) v) then
      ((ordinaryBlock z.1 (H n z) v).card:ℝ)^3 else 0}
  have den : 0<(n:ℝ)*(d n)^2 := mul_pos (by exact_mod_cast nz) (sq_pos_of_pos dp)
  let take (z : ReferenceInput n) := imageSet (prefixTemplate (⟨b ⟨n,z⟩,Nat.lt_succ_of_le (kn _ _ _)⟩ : Fin (n+1)))
  have fiber_set (z : ReferenceInput n) : Prod.mk z ⁻¹' E=take z ⁻¹' hit z := by
    ext π
    have non : 0≤T ⟨n,z⟩ π := sum_nonneg fun _ _ => by split_ifs <;> positivity
    change ε≤|T ⟨n,z⟩ π/((n:ℝ)*(d n)^2)-0| ↔ ε*n*(d n)^2≤T ⟨n,z⟩ π
    rw [sub_zero,abs_of_nonneg (div_nonneg non den.le),le_div_iff₀ den,mul_assoc]
  have fiber (z : ReferenceInput n) := original_prefix_seed_law (⟨b ⟨n,z⟩,Nat.lt_succ_of_le (kn _ _ _)⟩ : Fin (n+1))
  change (∫ z,(seeds (V:=Fin n) (b ⟨n,z⟩) (by simpa only [Fintype.card_fin] using kn n z.1 (H n z))).real (hit z) ∂P n)=
    ((P n).prod O).real E
  rw [measureReal_def,Measure.prod_apply E.to_countable.measurableSet,←integral_toReal
    (measurable_of_countable _).aemeasurable (.of_forall fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [fiber_set,←Measure.map_apply (measurable_of_countable (take z)) (hit z).to_countable.measurableSet]
  exact congrArg (fun m : Measure (Finset (Fin n)) => m.real (hit z)) (fiber z).symm

end GTAll.Quenched
