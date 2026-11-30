import GTAll.EREndMeans

set_option autoImplicit false

namespace GTAll.Endpoints
open Finset MeasureTheory GTAll.Marks GTAll.HitTimes

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def endpointMiss (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool) :=
  (ν.prod (binomLaw (Fin t) μ)).real {z | z.2<z.1}
noncomputable def endpointTwo (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool) :=
  ν.real {2}*(binomLaw (Fin t) μ).real (Set.Ici 2)

theorem er_endpoint_deviation (S : Finset V) (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {e : ℝ} (ep : 0<e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let N := (Fintype.card V:ℝ)
    P.real {w | let hit := totalHits w.1 (fullTape S w.1 w.2) t
      (hitᶜ.card:ℝ)>N*endpointMiss t ν μ+e ∨ ((hit.filter (fun v => w.1 v=2)).card:ℝ)<N*endpointTwo t ν μ-e}≤
      2*Real.exp (-2*e^2/N) := by
  classical
  let P := fun _ : V => rowLaw t ν μ
  let F := fun _ : V => refused t
  let G := fun _ : V => eligibleTwo t
  have mean := er_terminal_means t ν μ
  have hF : expectedCount P F=Fintype.card V*endpointMiss t ν μ := by
    simp only [expectedCount,P,F,mean.1,Finset.sum_const,card_univ,nsmul_eq_mul]; rfl
  have hG : expectedCount P G=Fintype.card V*endpointTwo t ν μ := by
    simp only [expectedCount,P,G,mean.2,Finset.sum_const,card_univ,nsmul_eq_mul]; rfl
  let A := {y : V → Row t | countTrue F y>expectedCount P F+e ∨ countTrue G y<expectedCount P G-e}
  have bound := endpoint_pair P F G (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _) ep
  have pre : (physicalRows (n:=n) S t) ⁻¹' A=
      {w | let hit := totalHits w.1 (fullTape S w.1 w.2) t
           (hitᶜ.card:ℝ)>Fintype.card V*endpointMiss t ν μ+e ∨ ((hit.filter (fun v => w.1 v=2)).card:ℝ)<Fintype.card V*endpointTwo t ν μ-e} := by
    ext w
    change (_>_ ∨ _<_) ↔ _
    rw [hF,hG,(two_endpoint_counts S t w).1,(two_endpoint_counts S t w).2]
    rfl
  dsimp only
  rw [←pre]
  exact (congrArg ENNReal.toReal ((physical_rows_law S t ν μ).measure_preimage A.to_countable.measurableSet.nullMeasurableSet)).le.trans bound

/-- Transfer the physical endpoint estimates to the closure on the event of
    passage. The exceptional probability of passage failure is measured on the
    original graph, so later drift estimates can be inserted directly. -/
theorem er_terminal_transfer (hn : Fintype.card V≤n) (S : Finset V) (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {e : ℝ} (ep : 0<e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let N := (Fintype.card V:ℝ)
    let early := {w : (V → ℕ) × Innovations n V | ∃ k≤t,S.card+lastingCount S w.1 (fullTape S w.1 w.2) k≤k}
    P.real {w | let T := ((closure (graph w.2.1) w.1 S).card:ℝ)
      N-T>N*endpointMiss t ν μ+e ∨ T<N*endpointTwo t ν μ-e}≤P.real early+2*Real.exp (-2*e^2/N) := by
  classical
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let A := {w : (V → ℕ) × Innovations n V | ∃ k≤t,S.card+lastingCount S w.1 (fullTape S w.1 w.2) k≤k}
  let B := {w : (V → ℕ) × Innovations n V | let hit := totalHits w.1 (fullTape S w.1 w.2) t
      (hitᶜ.card:ℝ)>Fintype.card V*endpointMiss t ν μ+e ∨ ((hit.filter (fun v => w.1 v=2)).card:ℝ)<Fintype.card V*endpointTwo t ν μ-e}
  apply (measureReal_mono (s₂:=A ∪ B) ?_).trans ((measureReal_union_le _ _).trans (add_le_add_left (er_endpoint_deviation S t ν μ ep) _))
  intro w bad
  by_cases h : w∈A
  · exact Or.inl h
  right
  have live (k) (ht : k≤t) : k<S.card+lastingCount S w.1 (fullTape S w.1 w.2) k :=
    lt_of_not_ge (fun q => h ⟨k,ht,q⟩)
  have counts := passage_counts hn S w.1 w.2 t live
  have limit := card_le_univ (closure (graph w.2.1) w.1 S)
  let hitt := totalHits w.1 (fullTape S w.1 w.2) t
  have end₁ : (Fintype.card V:ℝ)-(closure (graph w.2.1) w.1 S).card≤hittᶜ.card := by
    rw [←Nat.cast_sub limit]; exact_mod_cast counts.2.1
  have end₂ : ((hitt.filter (fun v => w.1 v=2)).card:ℝ)≤(closure (graph w.2.1) w.1 S).card := by exact_mod_cast counts.2.2
  rcases bad with miss|two
  · exact Or.inl (lt_of_lt_of_le miss end₁)
  · exact Or.inr (lt_of_le_of_lt end₂ two)

/-- Substitution of the stated deviation yields the paper's exact exponent. -/
theorem endpoint_exponent {N : ℝ} (hN : 0<N) :
    -2*(N^(2/3:ℝ))^2/N = -2*N^(1/3:ℝ) := by
  rw [←Real.rpow_mul_natCast hN.le,show (2/3:ℝ)*(2:ℕ)=(1/3:ℝ)+1 by norm_num,
    Real.rpow_add hN,Real.rpow_one]
  field_simp; ring

theorem er_terminal (hn : Fintype.card V≤n) (S : Finset V) (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let N := (Fintype.card V:ℝ)
    let early := {w : (V → ℕ) × Innovations n V | ∃ k≤t,S.card+lastingCount S w.1 (fullTape S w.1 w.2) k≤k}
    P.real {w | let T := ((closure (graph w.2.1) w.1 S).card:ℝ)
      N-T>N*endpointMiss t ν μ+N^(2/3:ℝ) ∨ T<N*endpointTwo t ν μ-N^(2/3:ℝ)}≤
          P.real early+2*Real.exp (-2*N^(1/3:ℝ)) := by
  have Np : 0<(Fintype.card V:ℝ) := by positivity
  exact (er_terminal_transfer hn S t ν μ (Real.rpow_pos_of_pos Np (2/3))).trans_eq
    (by rw [endpoint_exponent Np])

end GTAll.Endpoints
