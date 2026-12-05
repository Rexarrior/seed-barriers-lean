import GTAll.PrescribedWindowClockPath
import GTAll.ClockMoments

namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Marks GTAll.Rows GTAll.ERCenter

noncomputable def intervalHit (l r x : ℝ) : Bool := decide (l<x ∧ x≤r)
noncomputable def intervalRings {j : ℕ} (l r : ℝ) (x : Fin j → ℝ) : ℕ :=
  (univ.filter (fun i => intervalHit l r (x i)=true)).card

theorem interval_hit_measurable (l r : ℝ) : Measurable (intervalHit l r) := by
  apply measurable_to_bool
  have eq : (intervalHit l r) ⁻¹' {true}=Set.Ioc l r := by ext x; simp [intervalHit]
  rw [eq]; exact measurableSet_Ioc

theorem interval_hit_parameter {l r : ℝ} (ln : 0≤l) (lr : l≤r) :
    (lifetime.map (intervalHit l r)).real {true}=hitProb r-hitProb l := by
  have h u : (expired u) ⁻¹' {true} = Set.Iic u := by ext x; simp [expired]
  have cum u (pos : 0≤u) : lifetime.real (Set.Iic u)=hitProb u := by
    have id := expired_parameter pos
    rwa [map_measureReal_apply (expired_measurable u) (measurableSet_singleton true),h] at id
  rw [map_measureReal_apply (interval_hit_measurable l r) (measurableSet_singleton true)]
  have eq : (intervalHit l r) ⁻¹' {true}=Set.Iic r \ Set.Iic l := by ext x; simp [intervalHit,and_comm]
  rw [eq,measureReal_diff (Set.Iic_subset_Iic.mpr lr) measurableSet_Iic,cum r (ln.trans lr),cum l ln]

theorem interval_ring_decomposition {j : ℕ} {l r : ℝ} (lr : l≤r) (x : Fin j → ℝ) :
    ringCount l x+intervalRings l r x=ringCount r x := by
  let A := univ.filter (fun i => expired l (x i)=true)
  let B := univ.filter (fun i => intervalHit l r (x i)=true)
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro i a b
    have h : x i≤l := by simpa [A,expired] using a
    have k : l<x i ∧ x i≤r := by simpa [B,intervalHit] using b
    exact (not_lt_of_ge h) k.1
  change A.card+B.card=_
  rw [←card_union_of_disjoint d]
  apply congrArg card
  ext i
  simp only [A,B,mem_union,mem_filter,mem_univ,true_and,intervalHit,expired,decide_eq_true_eq]
  by_cases hit : x i≤l
  · simp [hit,hit.trans lr]
  · simp [hit,lt_of_not_ge hit]

theorem interval_clock_count_measurable (j : ℕ) (l r : ℝ) : Measurable (intervalRings (j:=j) l r) := by
  apply (measurable_of_countable (fun b : Fin j → Bool => (univ.filter (fun i => b i=true)).card)).comp
  exact measurable_pi_lambda _ (fun i => (interval_hit_measurable l r).comp (measurable_pi_apply i))

theorem interval_clock_payoff (j : ℕ) {l r : ℝ} (ln : 0≤l) (lr : l≤r) (f : ℕ → ℝ) :
    (∫ x,f (intervalRings l r x) ∂Measure.pi (fun _ : Fin j => lifetime))=bin (hitProb r-hitProb l) j f := by
  let b := lifetime.map (intervalHit l r)
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (interval_hit_measurable l r).aemeasurable
  have law := measurePreserving_pi (fun _ : Fin j => lifetime) (fun _ => b)
    (f:=fun _ => intervalHit l r) (fun _ => ⟨interval_hit_measurable l r,rfl⟩)
  have dist : (Measure.pi (fun _ : Fin j => lifetime)).map (intervalRings l r)=binomLaw (Fin j) b := by
    change _=Measure.map _ (Measure.pi (fun _ : Fin j => b))
    rw [←law.map_eq,Measure.map_map (measurable_of_countable _) law.measurable]
    rfl
  rw [←integral_map (interval_clock_count_measurable j l r).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,dist,binomial_integral,Fintype.card_fin]
  rw [show b.real {true}=hitProb r-hitProb l from interval_hit_parameter ln lr]

end GTAll.Clocks
