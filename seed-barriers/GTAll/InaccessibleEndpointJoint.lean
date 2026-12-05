import GTAll.InaccessibleEndpointDegrees
import GTAll.InaccessibleEndpointResidualMass
import GTAll.ClockMean
namespace GTAll.Quenched
open MeasureTheory Set Filter Real Topology GTAll.Clocks GTAll.Marks GTAll.ERCenter
open Classical

/-- Closure and degree legality together, on the very same original edge
array and the very same sampled thresholds, for every deterministic o(n) seed sequence. -/
theorem inaccessible_endpoint_with_legal_degrees {c : ℝ} (cp : 0<c)
    (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (edge : ∀ᶠ n : ℕ in atTop,(μ n).real {true}=(log n)^2/n)
    (S : (n : ℕ) → Finset (Fin n)) (small : Tendsto (fun n => ((S n).card:ℝ)/n) atTop (𝓝 0)) :
    let d := fun n : ℕ => (log (n:ℝ))^2
    let ν := fun n => residualThresholdLaw ⌊2*d n/5⌋₊ ((1-c/d n)/d n) (1/10)
    let P := fun n => (Measure.pi (fun _ : Fin n => ν n)).prod (innovationLaw n (Fin n) (μ n))
    Tendsto (fun n => (P n).real {w | n/4<(GTAll.closure (graph w.2.1) w.1 (S n)).card ∨
      ∃ i : Fin n,Nat.card ((graph w.2.1).neighborSet i)<w.1 i}) atTop (𝓝 0) := by
  intro d ν P
  have grow : Tendsto d atTop atTop := (tendsto_pow_atTop (by decide : 2≠0)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have rate : Tendsto (fun n : ℕ => 9*(n:ℝ)/5000) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<9)).atTop_div_const (by norm_num)
  have price := (tendsto_exp_neg_atTop_nhds_zero.comp rate).add (logarithmic_graph_minimum_degree μ edge)
  rw [add_zero] at price
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ price
  filter_upwards [inaccessible_original_graph_obstruction cp μ edge S small,grow.eventually_ge_atTop 100,grow.eventually_ge_atTop c]
    with n obstruct large cd
  let R := Measure.pi (fun _ : Fin n => ν n)
  let Q := Measure.pi (fun _ : Address n (Fin n) => μ n)
  let Q₀ := Measure.pi (fun _ : PairIndex (Fin n) => μ n)
  let u := (1-c/d n)/d n
  have dp : 0<d n := by linarith only [large]
  have up : 0≤u := div_nonneg (sub_nonneg.mpr ((div_le_one dp).mpr cd)) dp.le
  have room : u+1/10≤1 := by
    have upper : u≤1/100 := by apply (div_le_iff₀ dp).mpr;linarith only [div_nonneg cp.le dp.le,large]
    linarith only [upper]
  haveI : IsProbabilityMeasure (ν n) := residual_threshold_measure_probability _ up (by norm_num) room
  haveI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have finite : IsProbabilityMeasure (P n) := inferInstanceAs (IsProbabilityMeasure (R.prod _))
  let read := fun (x : Address n (Fin n) → Bool) (e : PairIndex (Fin n)) => x (.inl e.val)
  have eq (x) : graph x=graphOfPairs (read x) := by
    ext v j;exact ⟨fun h => ⟨h.1,h.2⟩,fun ⟨ne,on⟩ => ⟨ne,on⟩⟩
  have law : MeasurePreserving (fun w : (Fin n → ℕ) × Innovations n (Fin n) => read w.2.1) (P n) Q₀ := by
    have h₁ : MeasurePreserving Prod.snd (P n) (innovationLaw n (Fin n) (μ n)) := ⟨measurable_snd,by simp [P,R]⟩
    have h₂ : MeasurePreserving Prod.fst (innovationLaw n (Fin n) (μ n)) Q := ⟨measurable_fst,by simp [innovationLaw,Q]⟩
    have h₃ : MeasurePreserving read Q Q₀ := ⟨measurable_of_countable _,original_edges _⟩
    exact h₃.comp (h₂.comp h₁)
  have upper : ∀ᵐ (m : ℕ) ∂ν n,(m:ℝ)≤d n/2 := by
    have h := three_atom_upper_support ⌊2*d n/5⌋₊ u (1/10) (d n/2)
      ((Nat.floor_le (by positivity : 0≤2*d n/5)).trans (by linarith only [dp])) (by linarith only [large])
    rw [ae_iff]
    change (ν n) {m : ℕ | ¬(m:ℝ)≤d n/2}=0
    simp only [not_le]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have supports : ∀ᵐ r ∂R,∀ i : Fin n,(r i:ℝ)≤d n/2 := ae_all_iff.mpr fun i => (coordinate_law (fun _ : Fin n => ν n) i).quasiMeasurePreserving.ae upper
  have good : ∀ᵐ w ∂P n,∀ i : Fin n,(w.1 i:ℝ)≤d n/2 := Measure.quasiMeasurePreserving_fst.ae supports
  let A := {w : (Fin n → ℕ) × Innovations n (Fin n) | n/4<(GTAll.closure (graph w.2.1) w.1 (S n)).card}
  let D := {b : PairIndex (Fin n) → Bool | ∃ i,(Nat.card ((graphOfPairs b).neighborSet i):ℝ)<d n/2}
  let B := (fun w : (Fin n → ℕ) × Innovations n (Fin n) => read w.2.1) ⁻¹' D
  have inc : {w : (Fin n → ℕ) × Innovations n (Fin n) | w∈A ∨ ∃ i,Nat.card ((graph w.2.1).neighborSet i)<w.1 i}≤ᵐ[P n] (A∪B : Set _) := by
    filter_upwards [good] with w hw hit
    rcases hit with h|⟨i,hi⟩
    · exact Or.inl h
    · apply Or.inr
      refine ⟨i,lt_of_lt_of_le ?_ (hw i)⟩
      rw [←eq w.2.1];exact_mod_cast hi
  have bprob : (P n).real B=Q₀.real D := by
    rw [←law.map_eq, map_measureReal_apply law.measurable MeasurableSet.of_discrete]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)).trans
    ((measureReal_union_le A B).trans (add_le_add obstruct.2.2 bprob.le))
end GTAll.Quenched
