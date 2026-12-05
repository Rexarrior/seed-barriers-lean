import GTAll.ImmutablePrintedSeedCounts
namespace GTAll.ClockMargins
open GTAll.ERFixedMargin GTAll.ERCenter GTAll.Marks GTAll.Endpoints GTAll.GraphPorts GTAll.Clocks GTAll.Prescribed MeasureTheory Filter Real Topology Set
open Classical
set_option maxHeartbeats 600000
theorem printed_stable_er_fraction {c q γ : ℝ} (cp : 0<c) (qp : 0<q) (qu : q<1) (gp : 0<γ)
    (d : ℕ → ℝ) (dg : Tendsto d atTop atTop) (tiny : Tendsto (fun n : ℕ => d n^5/n) atTop (𝓝 0))
    [∀ n : ℕ,MeasurableSpace (Finset (Fin n))] [∀ n : ℕ,DiscreteMeasurableSpace (Finset (Fin n))]
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (rate : ∀ᶠ n : ℕ in atTop,(μ n).real {true}=d n/n)
    (laws : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n ∧ (ν n).real {2}=q ∧ (∀ᵐ z ∂ν n,z=1 ∨ z=2 ∨ z=n)) :
    let A (n : ℕ) := c^2/(2*((ν n).real {2}-(ν n).real {1})*d n^4)
    let a (n : ℕ) := min n ⌈(1+γ)*n*A n⌉₊
    (∀ᶠ n in atTop,a n=⌈(1+γ)*n*A n⌉₊) ∧
    ∀ ε>0,Tendsto (fun n : ℕ =>
      let P := (seeds (V:=Fin n) (a n) (by rw [Fintype.card_fin];exact min_le_left ..)).prod
        ((Measure.pi fun _ : Fin n => ν n).prod (innovationLaw n (Fin n) (μ n)))
      P.real {w | ε≤|((closure (graph w.2.2.1) w.2.1 w.1).card:ℝ)/n-q|}) atTop (𝓝 0) := by
  intro A a
  obtain ⟨asym,pos⟩ := stable_er_center_units cp.le qp dg ν (laws.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨ad,size,thin⟩ := stable_rounded_seed_parameters asym pos gp.le
  exact ⟨size.mono (fun _ z => z.1),actual_immutable_er_fraction cp qp qu gp d dg tiny ν μ rate laws a ad thin (size.mono fun _ z => z.2)⟩

theorem printed_stable_prescribed_fraction {c q γ C ξ : ℝ} (cp : 0<c) (qp : 0<q) (qu : q<1)
    (gp : 0<γ) (gu : γ≤1) (xp : 0<ξ) (d : ℕ → ℝ) (dg : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^7/n) atTop (𝓝 0)) (j : ∀ n,Fin n → ℕ)
    (avg : ∀ᶠ n in atTop,mean (fun i => (j n i:ℝ))=d n)
    (deg : ∀ᶠ n in atTop,∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (margin : ∀ᶠ n in atTop,ξ≤c+1-mean (fun i => ((j n i:ℝ)-d n)^2)/d n)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)]
    (laws : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n ∧ (ν n).real {2}=q ∧ (∀ᵐ z ∂ν n,z=1 ∨ z=2 ∨ z=n)) :
    let A n := stableListCenter (j n) (ν n) c (d n)
    let a (n : ℕ) := min n ⌈(1+γ)*n*A n⌉₊
    (∀ᶠ n in atTop,a n=⌈(1+γ)*n*A n⌉₊) ∧
    ∀ ε>0,∀ η>0,∀ᶠ n : ℕ in atTop,∀ [Nonempty (Fin n)] (k : ℕ) [Nonempty (Fin (endCount k))]
      [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
      (idx : Fin (endCount k) ≃ (Σ i,Fin (j n i)))
      [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ha : a n≤Fintype.card (Fin n)),
      (graphLaw (j n) (fun _ => ν n) idx (a n) ha).real
        {w | ε≤|((graphTerminal w.2.val w.1.2 w.1.1).card:ℝ)/n-q|}<η := by
  intro A a
  have z : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2} := by
    filter_upwards [laws,eventually_gt_atTop (0:ℕ)] with n law hn
    refine ⟨?_,law.1,law.2.1.ge⟩
    have none : ∀ᵐ k ∂ν n,k≠0 := law.2.2.mono fun k h => by rcases h with h|h|h <;> omega
    rw [measureReal_def,show (ν n) {0}=0 from (by simpa only [not_not,Set.setOf_eq_eq_singleton] using ae_iff.mp none),ENNReal.toReal_zero]
  obtain ⟨asym,pos⟩ := stable_list_center_units cp qp xp d dg j avg deg margin ν z
  obtain ⟨_,size,thin⟩ := stable_rounded_seed_parameters asym pos gp.le
  exact ⟨size.mono (fun _ z => z.1),actual_immutable_prescribed_fraction cp qp qu gp gu xp d dg sparse j avg deg margin ν laws a thin (size.mono fun _ z => z.2)⟩

/-- A limit below one half makes the half-activation probability vanish. -/
theorem stable_half_failure {q : ℝ} (below : q<1/2) {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)]
    (P : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (P n)] (T : ∀ n,Ω n → ℝ)
    (limit : ∀ ε>0,Tendsto (fun n => (P n).real {w | ε≤|T n w-q|}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).real {w | (1:ℝ)/2≤T n w}) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (limit (1/2-q) (sub_pos.mpr below))
  apply Filter.Eventually.of_forall;intro n
  refine measureReal_mono ?_ (measure_ne_top (P n) _)
  intro w h
  change (1:ℝ)/2≤T n w at h
  exact (sub_le_sub_right h q).trans (le_abs_self _)
end GTAll.ClockMargins
