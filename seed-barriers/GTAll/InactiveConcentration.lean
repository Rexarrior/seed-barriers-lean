import GTAll.SeedUniform

namespace GTAll.Clocks

open MeasureTheory Finset
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable [MeasurableSpace (Finset I)] [DiscreteMeasurableSpace (Finset I)]

/-- Both grid terms of the manuscript on the joint law of uniform fixed-size seeds
    and the original independent rows. The continuum bound is centered at the
    unconditional profile, and the seed term is exactly zero when all vertices are seeds. -/
theorem inactive_concentration (d : I → ℕ) (ν : I → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    {l r D e : ℝ} (hl : 0≤l) (hr : l≤r) (hD : 0<D) (he : 0<e)
    (degree : ∀ i,(d i:ℝ)≤D) (positive : ∀ i,∀ᵐ k ∂ν i,0<k) {a : ℕ} (ap : 0<a) (ha : a≤Fintype.card I) :
    let P := Measure.pi (fun i => clockRowLaw (d i) (ν i))
    let L := (Fintype.card I:ℝ)*D^2
    let N := ⌈4*(r-l)*L/e⌉₊+1
    ((seeds a ha).prod P).real {w | ∃ t∈Set.Icc l r,2*e+e/4 < |(∑ i,nonseedRow d w.1 t i (w.2 i))-meanProfile d ν a t|}≤
      2*N*(Real.exp (-(e^2)/(2*(varianceBudget d ν D (hitProb r)+D*e/3)))+
        (if a=Fintype.card I then 0 else Real.exp (-(e^2)/(2*a*D^2)))) := by
  let P := Measure.pi (fun i => clockRowLaw (d i) (ν i))
  let L := (Fintype.card I:ℝ)*D^2
  have pos : 0<L := by dsimp [L]; positivity
  obtain ⟨g,rangeG,bracket⟩ := concentration_mesh hr pos he
  let B := fun S : Finset I => ⋃ k,{w | e≤|rowDeviation d ν S (g k) w|}
  let A := ⋃ k,{S | e≤|inactiveProfile d ν S (g k)-meanProfile d ν a (g k)|}
  have row := finite_mixture_bound (seeds a ha) P B (fun S => fixed_seed_grid_bernstein d ν S g
    (fun k => ⟨hl.trans (rangeG k).1,(rangeG k).2⟩) hD he degree positive)
  have seed := seed_profile_grid d ν g hD he degree ap ha
  let R := {w : Finset I × (∀ i,(Fin (d i) → ℝ) × ℕ) | w.2∈B w.1}
  have inc : {w : Finset I × (∀ i,(Fin (d i) → ℝ) × ℕ) |
      ∃ t∈Set.Icc l r,2*e+e/4 < |(∑ i,nonseedRow d w.1 t i (w.2 i))-meanProfile d ν a t|} ⊆
      R ∪ (A ×ˢ Set.univ) := by
    rintro ⟨S,w⟩ ⟨t,ht,large⟩
    by_contra outside
    have rr : w∉B S := fun bad => outside (Or.inl bad)
    have ss : S∉A := fun bad => outside (Or.inr ⟨bad,Set.mem_univ _⟩)
    let H := fun u => ∑ i,nonseedRow d S u i (w i)
    let G := meanProfile d ν a
    have good (k) : |H (g k)-G (g k)|≤2*e := by
      have h1 : |rowDeviation d ν S (g k) w|≤e := le_of_not_ge (fun bad => rr (Set.mem_iUnion.mpr ⟨k,bad⟩))
      have h2 : |inactiveProfile d ν S (g k)-G (g k)|≤e := le_of_not_ge (fun bad => ss (Set.mem_iUnion.mpr ⟨k,bad⟩))
      change |H (g k)-inactiveProfile d ν S (g k)|≤e at h1
      linarith [abs_sub_le (H (g k)) (inactiveProfile d ν S (g k)) (G (g k))]
    obtain ⟨i,j,left,right,mesh⟩ := bracket t ht
    have unit : L*(g j-g i)≤e/4 := by
      have m := (le_div_iff₀ (by positivity : 0<4*L)).mp mesh
      linarith
    have bl : G (g i)-G t≤e/4 := (mean_profile_lipschitz d ν (hl.trans (rangeG i).1) left degree ha).2.trans
      ((mul_le_mul_of_nonneg_left (by linarith : t-g i≤g j-g i) pos.le).trans unit)
    have br : G t-G (g j)≤e/4 := (mean_profile_lipschitz d ν (hl.trans ht.1) right degree ha).2.trans
      ((mul_le_mul_of_nonneg_left (by linarith : g j-t≤g j-g i) pos.le).trans unit)
    exact (not_lt_of_ge (bracket_deviation left right (good i) (good j) (nonseed_antitone d S w) bl br)) large
  apply (measureReal_mono (μ:=(seeds a ha).prod P) inc).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  exact (add_le_add row seed).trans_eq (by push_cast; ring)

end GTAll.Clocks
