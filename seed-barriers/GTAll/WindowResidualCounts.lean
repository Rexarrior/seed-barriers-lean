import GTAll.AnnealedBernsteinRank
import GTAll.EndpointCounts
import GTAll.ComponentColumns

namespace GTAll.ERCenter
open MeasureTheory Finset GTAll.Rows GTAll.Marks GTAll.Endpoints
open Classical

/-- On passage to the chosen rank, the number outside the true closure is
bounded by the number of nonseed rows still below their threshold there. -/
theorem residual_at_passed_rank {n : ℕ} (S : Finset (Fin n)) (r : Fin n → ℕ)
    (z : Innovations n (Fin n)) (h : ℕ) (pass : h≤(closure (graph z.1) r S).card) :
    n-(closure (graph z.1) r S).card ≤ n-S.card-lastingCount S r (fullTape S r z) h := by
  let T := (closure (graph z.1) r S).card
  have tn : T≤n := by simpa only [Fintype.card_fin] using (closure (graph z.1) r S).card_le_univ
  have bounds := (full_extinction (by simp only [Fintype.card_fin,le_refl]) S r z).1
  change (S.card:ℤ)+(lastingCount S r (fullTape S r z) T:ℤ)-(T:ℤ)=0 at bounds
  have stop : S.card+lastingCount S r (fullTape S r z) T=T := by omega
  have mono : lastingCount S r (fullTape S r z) h≤lastingCount S r (fullTape S r z) T := by
    rw [lasting_eq S r z h (pass.trans tn),lasting_eq S r z T tn]
    apply card_le_card
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,(mem_filter.mp hi).2.trans ?_⟩
    apply card_le_card
    intro j hbit
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hbit).2.1.trans_le pass,(mem_filter.mp hbit).2.2⟩
  omega

/-- Finite binomial failure count, with the sharp one-sided Hoeffding
constant and the union bound for any failure. Both hold at zero rows. -/
theorem failed_binomial_prices (I : Type*) [Fintype I] (b : Measure Bool) [IsProbabilityMeasure b]
    {e : ℝ} (ep : 0<e) :
    let m := Fintype.card I
    let η := b.real {false}
    (binomLaw I b).real {j : ℕ | (m:ℝ)*η+e<(m-j:ℕ)}≤Real.exp (-2*e^2/(m:ℝ)) ∧
    (binomLaw I b).real {j : ℕ | j<m}≤(m:ℝ)*η := by
  intro m η
  let P := Measure.pi (fun _ : I => b)
  let hit (u : I → Bool) := (univ.filter fun i => u i=true).card
  have cnt (u : I → Bool) : m-hit u=(univ.filter fun i => u i=false).card := by
    have v := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset I)) (fun i => u i=true)
    simp only [Bool.not_eq_true,card_univ] at v
    dsimp [hit,m]; omega
  change (P.map hit).real _≤_ ∧ (P.map hit).real _≤_
  rw [map_measureReal_apply (measurable_of_countable hit) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_of_countable hit) MeasurableSet.of_discrete]
  constructor
  · by_cases non : Nonempty I
    · letI := non
      let f (_ : I) := Bool.not
      have bd := endpoint_upper (fun _ : I => b) f (fun _ => measurable_of_countable _) ep
      apply (measureReal_mono ?_).trans bd
      intro u hu
      have score : countTrue f u=(m-hit u:ℕ) := by
        rw [cnt]; simp [countTrue,f,←sum_filter]
      have mean : expectedCount (fun _ : I => b) f=(m:ℝ)*η := by
        simp [expectedCount,f,η,m,nsmul_eq_mul]
      change e≤countTrue f u-expectedCount (fun _ : I => b) f
      rw [score,mean]
      exact (le_sub_iff_add_le').mpr (show (m:ℝ)*η+e<((m-hit u:ℕ):ℝ) from hu).le
    · letI := not_nonempty_iff.mp non
      have zero : m=0 := Fintype.card_eq_zero
      simp [zero,hit,not_lt_of_ge ep.le]
  · let A (i : I) := {u : I → Bool | u i=false}
    apply (measureReal_mono (s₂:=⋃ i,A i) ?_).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    · intro u hu
      have h : 0<(univ.filter fun i => u i=false).card := (cnt u) ▸ Nat.sub_pos_of_lt (show hit u<m from hu)
      obtain ⟨i,hi⟩ := card_pos.mp h
      exact Set.mem_iUnion.mpr ⟨i,(mem_filter.mp hi).2⟩
    · have point (i : I) : P.real (A i)=η := by
        have eq := GTAll.Clocks.coordinate_law (fun _ : I => b) i
        exact congrArg ENNReal.toReal (eq.measure_preimage (measurableSet_singleton false).nullMeasurableSet)
      simp only [point,sum_const,card_univ,nsmul_eq_mul,m,le_refl]

end GTAll.ERCenter
