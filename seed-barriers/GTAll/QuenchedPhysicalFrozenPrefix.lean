import GTAll.QuenchedOriginalAtomTerminal
namespace GTAll.ERCenter
open Set MeasureTheory ProbabilityTheory GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Service GTAll.SeedCoupling
open scoped Classical

/-- At each positive-mass observation the conditional CDF of the true first
prefix is the fixed-size seed and original free-edge terminal probability
on the full reassembled graph, with the actual observation-dependent budget. -/
theorem selected_prefix_cdf_on_frozen_graph {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (b : ℕ) (K : PrefixObservation n → ℝ) (w t : ℝ) (wp : 0<w)
    (r : Fin n → ℕ) (positive : ∀ v,0<r v) (H : SimpleGraph (Ordinary r))
    (nonneg : 0≤K ⟨r,H⟩+t*w) (legal : ⌊K ⟨r,H⟩+t*w⌋₊≤n) :
    let o : PrefixObservation n := ⟨r,H⟩
    let σ := seeds (V:=Fin n) ⌊K o+t*w⌋₊ (by simpa only [Fintype.card_fin] using legal)
    let ord := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let env := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let P := ord.prod env
    let obs (z : Equiv.Perm (Fin n) × ReferenceInput n) := prefixObservation z.2
    let U (z : Equiv.Perm (Fin n) × ReferenceInput n) := ((firstPrefixHit (graph z.2.2) z.2.1 z.1 b:ℝ)-K (obs z))/w
    let D := randomEdges (Finset.univ.filter (fun v => 2≤r v))
    let Q := Measure.pi (fun _ : ↥D => μ)
    (P.map obs) {o}≠0 → (condDistrib U obs P o).real (Iic t)=
      (σ.prod Q).real {z | b≤(closure (graphFromObservation r H z.2) r z.1).card} := by
  intro o σ ord env P obs U D Q mass
  let O := {z : ReferenceInput n | prefixObservation z=o}
  have m := selected_prefix_cdf_on_atom ν μ b K w t wp o nonneg legal mass
  have realMass : (P.map obs).real {o}≠0 :=
    ENNReal.toReal_ne_zero.mpr ⟨mass,measure_ne_top _ _⟩
  have seen : obs ⁻¹' {o}=Set.univ ×ˢ O := by
    ext z; exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  rw [map_measureReal_apply (measurable_of_countable obs) (measurableSet_singleton o),seen] at realMass
  change (ord.prod env).real (Set.univ ×ˢ O)≠0 at realMass
  rw [measureReal_prod_prod,measureReal_univ_eq_one,one_mul] at realMass
  have prodMass := original_terminal_observation_mass ν μ σ b r positive H
  change (condDistrib U obs P o).real (Iic t)=_
  rw [m,prodMass]
  change env.real O*_ /env.real O=_
  field_simp
  rfl
end GTAll.ERCenter
