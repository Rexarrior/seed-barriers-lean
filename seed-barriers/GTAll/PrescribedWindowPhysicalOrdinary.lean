import GTAll.PrescribedWindowClockRanks
import GTAll.ClockTileTimes

namespace GTAll.Clocks
open MeasureTheory GTAll.GaussianLimit GTAll.ClockMargins Finset

/-- The actual centered and normalized ordinary loss at exposure z.
The set S consists of the particular labels already declared seeds. -/
noncomputable def ordinaryRankHeight {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (q z σ : ℝ) (ω : ∀ i,(Fin (j i) → ℝ) × ℕ) : ℝ :=
  ∑ i ∈ univ \ S, ((if firstOrdinaryHit (j i) (clockTime z) (ω i) then 1 else 0)
    - q*(1-(1-z)^(j i))) * (j i:ℝ)/σ

noncomputable def ordinaryRankMark (j : ℕ) (ν : Measure ℕ) (z : ℝ) : Measure Bool :=
  (clockRowLaw j ν).map (firstOrdinaryHit j (clockTime z))

instance ordinaryRankMark_probability (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] (z : ℝ) :
    IsProbabilityMeasure (ordinaryRankMark j ν z) :=
  isProbabilityMeasure_map (first_ordinary_hit_measurable j _).aemeasurable

theorem ordinary_rank_parameter (j : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] {z : ℝ}
    (zn : 0≤z) (zl : z<1) :
    (ordinaryRankMark j ν z).real {true}=ν.real {1}*(1-(1-z)^j) := by
  have time := clock_inverse zn le_rfl zl
  simpa only [ordinaryRankMark,time.2.1] using first_ordinary_hit_mass j time.1 ν

/-- Push the joint law on the actual threshold labels and exponential stubs
through the centered loss. All seed ranks and the normalization are exact. -/
theorem ordinary_rank_height_distribution {n : ℕ} (j : Fin n → ℕ) (S : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] {z : ℝ} (zn : 0≤z) (zl : z<1) (σ : ℝ) :
    let b i := ordinaryRankMark (j i) ν z
    let a i := if i∈S then 0 else (j i:ℝ)/σ
    (Measure.pi (fun i => clockRowLaw (j i) ν)).map (ordinaryRankHeight j S (ν.real {1}) z σ) =
      (Measure.pi b).map (weightedBernoulli b a) := by
  classical
  intro b a
  let hits (ω : ∀ i,(Fin (j i) → ℝ) × ℕ) i := firstOrdinaryHit (j i) (clockTime z) (ω i)
  have hm : Measurable hits := measurable_pi_lambda _ (fun i => (first_ordinary_hit_measurable _ _).comp (measurable_pi_apply i))
  have law := joint_first_ordinary_hits j (clockTime z) (fun _ => ν)
  change (Measure.pi _).map hits=Measure.pi b at law
  rw [←law,Measure.map_map (measurable_of_countable _) hm]
  congr 1
  funext ω
  unfold ordinaryRankHeight weightedBernoulli
  simp only [Function.comp_apply]
  have idx : univ \ S = univ.filter (fun i => i∉S) := by ext i; simp
  rw [idx,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases seeded : i∈S
  · simp [a,seeded]
  · simp only [seeded,not_false_eq_true,if_true,a,if_false,b,ordinary_rank_parameter _ _ zn zl,hits]
    ring

end GTAll.Clocks
