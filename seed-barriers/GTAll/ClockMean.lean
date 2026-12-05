import GTAll.ClockMixture
import Mathlib.Probability.Independence.Basic

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory GTAll.ERCenter Finset Set

noncomputable def clockRowLaw (j : ℕ) (ν : Measure ℕ) :=
  (Measure.pi (fun _ : Fin j => lifetime)).prod ν

instance (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (clockRowLaw j ν) := by
  unfold clockRowLaw; infer_instance

noncomputable def inactiveEnds (j : ℕ) (u : ℝ) (w : (Fin j → ℝ) × ℕ) : ℝ :=
  if ringCount u w.1<w.2 then (j:ℝ)-ringCount u w.1 else 0

theorem measurable_ring (j : ℕ) (u : ℝ) : Measurable (ringCount (j:=j) u) := by
  apply (measurable_of_countable (fun b : Fin j → Bool => (univ.filter (fun i => b i=true)).card)).comp
  exact measurable_pi_lambda _ (fun i => (expired_measurable u).comp (measurable_pi_apply i))

theorem inactive_integrable (j : ℕ) (u : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Integrable (inactiveEnds j u) (clockRowLaw j ν) := by
  let P := clockRowLaw j ν
  have hm : Measurable (fun w : (Fin j → ℝ) × ℕ => ringCount u w.1) := (measurable_ring j u).comp (measurable_fst (β:=ℕ))
  have mse : Measurable (inactiveEnds j u) := (measurable_const.sub ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hm)).ite
    (measurableSet_lt hm measurable_snd) measurable_const
  apply (integrable_const (μ:=P) (j:ℝ)).mono' mse.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  rintro ⟨w,r⟩
  have sz : (ringCount u w:ℝ)≤j := by
    exact_mod_cast (show ringCount u w≤j from (card_filter_le _ _).trans_eq (by simp))
  unfold inactiveEnds; split_ifs <;> simp [Real.norm_eq_abs,sub_nonneg.mpr sz,abs_of_nonneg,Nat.cast_nonneg]

theorem inactive_mean (j : ℕ) {u : ℝ} (hu : 0≤u) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∫ w,inactiveEnds j u w ∂clockRowLaw j ν=
      j*(1-hitProb u)*(1-GTAll.Rows.bin (hitProb u) (j-1) (thresholdCDF ν)) := by
  rw [clockRowLaw,integral_prod _ (inactive_integrable j u ν)]
  have inner (x : Fin j → ℝ) : (∫ r,inactiveEnds j u (x,r) ∂ν)=
      ((j:ℝ)-ringCount u x)*ν.real (Ioi (ringCount u x)) := by
    have eq (r : ℕ) : inactiveEnds j u (x,r)=(Ioi (ringCount u x)).indicator (fun _ => ((j:ℝ)-ringCount u x)) r := by
      by_cases h : ringCount u x<r <;> simp [inactiveEnds,Set.indicator_apply,h]
    simp_rw [eq]; rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_comm]
  simp_rw [inner]; exact clock_threshold_payoff j hu ν

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem coordinate_law {A : V → Type*} [∀ i,MeasurableSpace (A i)] (m : ∀ i,Measure (A i))
    [∀ i,IsProbabilityMeasure (m i)] (i : V) :
    MeasurePreserving (Function.eval i) (Measure.pi m) (m i) := by
  refine ⟨measurable_pi_apply _,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply _) hs,← Set.univ_pi_update_univ,Measure.pi_pi]
  rw [prod_eq_single i]
  · simp
  · intro k _ ne; rw [Function.update_of_ne ne]; simp
  · simp

theorem clock_joint_mean (degree : V → ℕ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)] (a : ℕ) (ha : a≤Fintype.card V)
    (hm : 0<∑ i,(degree i:ℝ)) {u : ℝ} (hu : 0≤u) :
    let P := Measure.pi (fun i => clockRowLaw (degree i) (ν i))
    let H := fun (w : Finset V × (∀ i,(Fin (degree i) → ℝ) × ℕ)) =>
      ∑ i,if i∉w.1 then inactiveEnds (degree i) u (w.2 i) else 0
    let alpha := a/(Fintype.card V:ℝ)
    let M := ∑ i,(degree i:ℝ)
    let F := vertexResponse degree (fun i => thresholdCDF (ν i)) (hitProb u)
    (∫ w,H w ∂(seeds a ha).prod P)=(1-alpha)*M*(1-hitProb u)*(1-F) ∧
      M*Real.exp (-2*u)-(∫ w,H w ∂(seeds a ha).prod P)=M*(1-hitProb u)*(alpha+(1-alpha)*F-hitProb u) := by
  let P := Measure.pi (fun i => clockRowLaw (degree i) (ν i))
  let f := fun i => inactiveEnds (degree i) u
  let Y := fun i (w : ∀ i,(Fin (degree i) → ℝ) × ℕ) => f i (w i)
  have coord (i : V) := coordinate_law (fun i => clockRowLaw (degree i) (ν i)) i
  have integ (i : V) : Integrable (Y i) P := ((coord i).integrable_comp (inactive_integrable (degree i) u (ν i)).aestronglyMeasurable).mpr (inactive_integrable _ u _)
  have marg (i : V) : (∫ w,Y i w ∂P)=GTAll.Rows.bin (hitProb u) (degree i)
      (fun k => ((degree i:ℝ)-k)*(1-thresholdCDF (ν i) k)) := by
    have id : (∫ w,Y i w ∂P)=∫ v,f i v ∂clockRowLaw (degree i) (ν i) := by
      rw [← (coord i).map_eq,integral_map (coord i).measurable.aemeasurable]
      simpa only [(coord i).map_eq] using (inactive_integrable (degree i) u (ν i)).aestronglyMeasurable
    exact id.trans ((inactive_mean _ hu _).trans (weighted_failures _ _ _).symm)
  have res := unseeded_integral P a ha Y integ
  simp_rw [marg] at res
  dsimp only
  rw [show (∫ w : Finset V × (∀ i,(Fin (degree i) → ℝ) × ℕ),∑ i,if i∉w.1 then inactiveEnds (degree i) u (w.2 i) else 0
    ∂(seeds a ha).prod P)=_ from res]
  exact expected_drift degree (fun i => thresholdCDF (ν i)) _ _ hm

end GTAll.Clocks
