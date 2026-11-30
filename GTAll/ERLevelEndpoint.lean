import GTAll.ThresholdEndpoints

namespace GTAll.Endpoints
open GTAll.HitTimes GTAll.Marks MeasureTheory Finset
set_option autoImplicit false

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {n : ℕ}

/-- The same original ER tape supplies the entire chosen-threshold endpoint
    and total-miss counts, including independent mark rows for the seeds. -/
theorem er_level_transfer (hn : Fintype.card V≤n) (S : Finset V) (t j : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {e : ℝ} (ep : 0<e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    let N := (Fintype.card V:ℝ)
    let B := binomLaw (Fin t) μ
    let early := {w : (V → ℕ) × Innovations n V | ∃ k≤t,S.card+lastingCount S w.1 (fullTape S w.1 w.2) k≤k}
    P.real {w | let T := ((closure (graph w.2.1) w.1 S).card:ℝ)
      N-T>N*endpointMiss t ν μ+e ∨ T<N*(ν.real {j}*B.real (Set.Ici j))-e}≤P.real early+2*Real.exp (-2*e^2/N) := by
  classical
  let B := binomLaw (Fin t) μ
  haveI : IsProbabilityMeasure B := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let X := fun v : Row t => (rowCount t v.2,v.1)
  let F := fun w : (V → ℕ) × Innovations n V => fun i => X (physicalRows S t w i)
  have counts : MeasurePreserving X (rowLaw t ν μ) (B.prod ν) := by
    have row : MeasurePreserving (rowCount (n:=t) t) _ B := ⟨measurable_of_countable _,row_count_law μ t le_rfl⟩
    exact Measure.measurePreserving_swap.comp ((MeasurePreserving.id ν).prod row)
  have law : MeasurePreserving F P (Measure.pi (fun _ : V => B.prod ν)) :=
    (measurePreserving_pi _ _ (fun _ => counts)).comp (physical_rows_law S t ν μ)
  let A := {w : V → ℕ × ℕ | expectedCount (fun _ : V => B.prod ν) (fun _ => pairMiss)+e<countTrue (fun _ => pairMiss) w ∨
    countTrue (fun _ => pairLevel j) w<expectedCount (fun _ : V => B.prod ν) (fun _ => pairLevel j)-e}
  have fail := (law.measureReal_preimage (s:=A) A.to_countable.measurableSet.nullMeasurableSet).le.trans
    (endpoint_pair (fun _ : V => B.prod ν) _ _ (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _) ep)
  have miss : (B.prod ν).real {z | pairMiss z=true}=endpointMiss t ν μ := by
    have swap : MeasurePreserving Prod.swap (B.prod ν) (ν.prod B) := Measure.measurePreserving_swap
    simpa only [pairMiss,decide_eq_true_eq,endpointMiss] using swap.measureReal_preimage (s:={k : ℕ × ℕ | k.2<k.1}) MeasurableSet.of_discrete.nullMeasurableSet
  have level : (B.prod ν).real {z | pairLevel j z=true}=ν.real {j}*B.real (Set.Ici j) := by
    rw [show {z | pairLevel j z=true}=Set.Ici j ×ˢ ({j}:Set ℕ) by ext z; simp [pairLevel],measureReal_prod_prod,mul_comm]
  let early := {w : (V → ℕ) × Innovations n V | ∃ k≤t,S.card+lastingCount S w.1 (fullTape S w.1 w.2) k≤k}
  apply (measureReal_mono (s₂:=early ∪ F ⁻¹' A) ?_).trans ((measureReal_union_le _ _).trans (add_le_add_left fail _))
  intro w bad; by_cases b : w∈early
  · exact Or.inl b
  right
  have positive (k : ℕ) (hk : k≤t) : k<S.card+lastingCount S w.1 (fullTape S w.1 w.2) k := lt_of_not_ge (fun q => b ⟨k,hk,q⟩)
  have passed := (passage_counts hn S w.1 w.2 t positive).1.le
  have reach := hit_vertices_in_closure hn S w.1 w.2 t passed
  let hit := totalHits w.1 (fullTape S w.1 w.2) t
  let N := (Fintype.card V:ℝ)
  let T := ((closure (graph w.2.1) w.1 S).card:ℝ)
  have upper : N-T≤countTrue (fun _ => pairMiss) (F w) := by
    change _≤countTrue (fun _ => refused t) (physicalRows S t w)
    rw [(two_endpoint_counts S t w).1,card_compl,Nat.cast_sub (card_le_univ _)]
    exact sub_le_sub_left (by dsimp [T]; exact_mod_cast Finset.card_le_card reach) _
  have lower : countTrue (fun _ => pairLevel j) (F w)≤T := by
    simp only [countTrue,Finset.sum_boole]
    apply Nat.cast_le.mpr; apply card_le_card
    intro v he
    have ok : j≤rowCount t (fun i : Fin t => fullTape S w.1 w.2 (i.val,v)) ∧ w.1 v=j := of_decide_eq_true (mem_filter.mp he).2
    exact reach (mem_filter.mpr ⟨mem_univ _,ok.2 ▸ ok.1⟩)
  change (_+e<_ ∨ _<_-e)
  simp only [expectedCount,miss,level,sum_const,card_univ,nsmul_eq_mul]
  exact bad.imp (fun ex => ex.trans_le upper) (fun ex => lower.trans_lt ex)
end GTAll.Endpoints
