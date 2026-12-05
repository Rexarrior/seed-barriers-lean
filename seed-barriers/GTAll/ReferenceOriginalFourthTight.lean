import GTAll.ReferenceEnvironmentData
import GTAll.QueueIntegratedPower

namespace GTAll.Quenched
open Filter Set Topology MeasureTheory GTAll.Marks Classical

/-- On the original label/graph environment S₄/(nd⁴) is bounded in
probability, in multiplier form. The fourth moment is integrated only
on the ordinary-count band, whose complement is paid in probability. -/
theorem original_fourth_times_vanishing {d : ℕ → ℝ} {c qmin : ℝ} (cp : 0<c) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (low : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (high : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2})
    (r : ℕ → ℝ) (rn : ∀ᶠ n in atTop,0≤r n) (rs : Tendsto r atTop (𝓝 0)) :
    let P := referenceEnvironmentLaw ν μ
    Tendsto (fun i : EnvironmentPoint => r i.1*empiricalPower 4 i/(i.1*(d i.1)^4)) (environmentFilter P) (𝓝 0) := by
  intro P
  let a := c/2
  have ap : 0<a := half_pos cp
  let A (n : ℕ) := {z : ReferenceInput n | a/d n≤1-(Fintype.card (Ordinary z.1):ℝ)*(μ n).real {true}}
  let l := environmentFilter P
  have idx := environment_index_tendsto P
  have counts := (original_environment_limits cp qp pos low high ν μ label edge two).2.2.2
  have band : ∀ᶠ i : EnvironmentPoint in l,i.2∈A i.1 := by
    filter_upwards [idx.eventually pos,idx.eventually edge,counts.eventually (lt_mem_nhds (show a<c by dsimp [a]; linarith only [cp]))] with i dp E slack
    change a/d i.1≤1-(Fintype.card (Ordinary i.2.1):ℝ)*(μ i.1).real {true}
    rw [E,div_le_iff₀ dp]
    have id : (Fintype.card (Ordinary i.2.1):ℝ)=empiricalAtom 1 i := by exact congrArg (fun m : ℕ => (m:ℝ)) (Fintype.card_subtype (fun v => i.2.1 v=1))
    rw [id]; linarith only [slack]
  have bandCost : Tendsto (fun n => (P n).real (A n)ᶜ) atTop (𝓝 0) := band
  apply (environment_limit_iff P _ 0).mpr
  intro ε ep
  have tiny := (rs.const_mul (192/(a^5*ε))).add bandCost
  rw [mul_zero,zero_add] at tiny
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ tiny
  filter_upwards [pos,edge,rn,eventually_gt_atTop (0:ℕ)] with n dp E nneg nz
  let F (z : ReferenceInput n) := empiricalPower 4 ⟨n,z⟩
  let G z := r n*F z/((n:ℝ)*d n^4)
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have denom := mul_pos np (pow_pos dp 4)
  have range (z : ReferenceInput n) : F z∈Icc 0 ((n:ℝ)^4) := by
    let H := (graph z.2).induce {v | z.1 v=1}
    have bound := ordinary_power_range H 3
    have card : Fintype.card (Ordinary z.1)≤n := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => z.1 i=1)
    exact ⟨bound.1,bound.2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card) _)⟩
  have posG z : 0≤G z := div_nonneg (mul_nonneg nneg (range z).1) denom.le
  have fi : Integrable F (P n) := (integrable_const ((n:ℝ)^4)).mono' (measurable_of_countable F).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (range z).1]; exact (range z).2)
  have gm : Integrable G ((P n).restrict (A n)) := ((fi.integrableOn.const_mul (r n)).div_const _)
  let bad := {z | ε≤G z}
  have pay := mul_meas_ge_le_integral_of_nonneg (μ:=(P n).restrict (A n)) (f:=G) (.of_forall posG) gm ε
  have meas : MeasurableSet bad := bad.to_countable.measurableSet
  have rest : ((P n).restrict (A n)).real bad=(P n).real (bad∩A n) := by simp only [measureReal_def,Measure.restrict_apply meas]
  change ε*((P n).restrict (A n)).real bad≤∫ z in A n,G z ∂P n at pay
  rw [rest] at pay
  have raw := integrated_ordinary_band_power n n 2 nz (ν n) (μ n) dp ap E (A n) (fun _ h => h)
  have fourth : (∫ z in A n,F z ∂P n)≤192/a^5*n*d n^4 := by
    apply raw.trans_eq
    norm_num [Nat.factorial]; ring_nf; simp
  have total : (∫ z in A n,G z ∂P n)≤192/a^5*r n := by
    dsimp only [G]
    rw [integral_div,integral_const_mul]
    apply (div_le_iff₀ denom).mpr
    linarith only [mul_le_mul_of_nonneg_left fourth nneg]
  have small : (P n).real (bad∩A n)≤192/(a^5*ε)*r n := by
    apply (le_of_mul_le_mul_left _ ep)
    apply (pay.trans total).trans_eq
    field_simp [ep.ne',ap.ne']; ring
  have incl : {z : ReferenceInput n | ε≤|G z-0|}⊆(bad∩A n)∪(A n)ᶜ := by
    intro z hz
    change ε≤|G z-0| at hz
    by_cases mem : z∈A n
    · exact Or.inl ⟨by change ε≤G z; simpa only [sub_zero,abs_of_nonneg (posG z)] using hz,mem⟩
    · exact Or.inr mem
  exact (measureReal_mono (μ:=P n) incl).trans ((measureReal_union_le _ _).trans (add_le_add_right small _))

end GTAll.Quenched
