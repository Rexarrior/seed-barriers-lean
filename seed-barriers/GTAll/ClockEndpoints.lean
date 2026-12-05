import GTAll.ERTerminal
import GTAll.ClockExpectation

set_option autoImplicit false

namespace GTAll.Endpoints
open Finset MeasureTheory GTAll.Marks GTAll.Clocks GTAll.ClockQueue

noncomputable def marksLaw (k : ℕ) (u : ℝ) := binomLaw (Fin k) (lifetime.map (expired u))
def pairMiss (w : ℕ × ℕ) := decide (w.1<w.2)
def pairTwo (w : ℕ × ℕ) := decide (2≤w.1 ∧ w.2=2)

variable {V : Type*} [Fintype V]

theorem clock_test_law (d : V → ℕ) (u : ℝ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun (w : ∀ i,(Fin (d i) → ℝ) × ℕ) i => (ringCount u (w i).1,(w i).2))
      (Measure.pi (fun i => clockRowLaw (d i) (ν i))) (Measure.pi (fun i => (marksLaw (d i) u).prod (ν i))) := by
  haveI : IsProbabilityMeasure (lifetime.map (expired u)) := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  haveI (k : ℕ) : IsProbabilityMeasure (marksLaw k u) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  apply measurePreserving_pi (fun i => clockRowLaw (d i) (ν i)) (fun i => (marksLaw (d i) u).prod (ν i))
    (f:=fun i (v : (Fin (d i) → ℝ) × ℕ) => (ringCount u v.1,v.2))
  intro i
  have h : MeasurePreserving (ringCount (j:=d i) u) _ (marksLaw (d i) u) := ⟨measurable_ring _ _,count_distribution _ _⟩
  exact h.prod (MeasurePreserving.id (ν i))

variable [Nonempty V]
/-- The two empirical terminal means and their joint one-sided cost on the
    original clock rows, with arbitrary independent threshold laws. -/
theorem clock_endpoint_deviation (d : V → ℕ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (u : ℝ) {e : ℝ} (ep : 0<e) :
    let P := Measure.pi (fun i => clockRowLaw (d i) (ν i))
    let M := ∑ i,((marksLaw (d i) u).prod (ν i)).real {z | z.1<z.2}
    let T := ∑ i,(ν i).real {2}*(marksLaw (d i) u).real (Set.Ici 2)
    let rows := fun (w : ∀ i,(Fin (d i) → ℝ) × ℕ) i => (ringCount u (w i).1,(w i).2)
    P.real {w | M+e<countTrue (fun _ : V => pairMiss) (rows w) ∨ countTrue (fun _ : V => pairTwo) (rows w)<T-e}≤
      2*Real.exp (-2*e^2/(Fintype.card V:ℝ)) := by
  haveI : IsProbabilityMeasure (lifetime.map (expired u)) := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  haveI (i : V) : IsProbabilityMeasure (marksLaw (d i) u) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let P := fun i => (marksLaw (d i) u).prod (ν i)
  let A := {z : V → ℕ × ℕ | expectedCount P (fun _ => pairMiss)+e<countTrue (fun _ => pairMiss) z ∨
      countTrue (fun _ => pairTwo) z<expectedCount P (fun _ => pairTwo)-e}
  have eq₁ : expectedCount P (fun _ => pairMiss)=∑ i,((marksLaw (d i) u).prod (ν i)).real {z | z.1<z.2} := by
    simp [expectedCount,pairMiss,P]
  have eq₂ : expectedCount P (fun _ => pairTwo)=∑ i,(ν i).real {2}*(marksLaw (d i) u).real (Set.Ici 2) := by
    have box : {z | pairTwo z=true}=(Set.Ici 2) ×ˢ ({2}:Set ℕ) := by ext z; simp [pairTwo]
    simp only [expectedCount,P,box,measureReal_prod_prod]; apply sum_congr rfl; intro i _; ring
  have law := clock_test_law d u ν
  have prob := congrArg ENNReal.toReal (law.measure_preimage A.to_countable.measurableSet.nullMeasurableSet)
  have tail := endpoint_pair P (fun _ => pairMiss) (fun _ => pairTwo) (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _) ep
  change (Measure.pi (fun i => clockRowLaw (d i) (ν i))).real _ ≤ _
  rw [←eq₁,←eq₂]
  exact prob.le.trans tail

/-- In the iid threshold case the threshold-two mean factors into the atom at
    two and the average success probability of the heterogeneous count laws. -/
theorem iid_two_mean (B : V → Measure ℕ) [∀ i,IsProbabilityMeasure (B i)] (q₂ : ℝ) :
    (∑ i,q₂*(B i).real (Set.Ici 2))/(Fintype.card V:ℝ)=
      q₂*(1-(∑ i,(B i).real {k | k<2})/(Fintype.card V:ℝ)) := by
  have h (i : V) : (B i).real (Set.Ici 2)=1-(B i).real {k | k<2} := by
    have eq : Set.Ici 2=({k : ℕ | k<2})ᶜ := by ext k; simp
    rw [eq,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
  have np : 0<(Fintype.card V:ℝ) := by positivity
  simp_rw [h]; rw [←mul_sum,sum_sub_distrib]; simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  field_simp

theorem clock_beta_parameter {β : ℝ} (lo : 0≤β) (hi : β<1) :
    0≤ -Real.log (1-β) ∧ (lifetime.map (expired (-Real.log (1-β)))).real {true}=β := by
  have pos : 0<1-β := sub_pos.mpr hi
  have valid : 0≤ -Real.log (1-β) := neg_nonneg.mpr (Real.log_nonpos pos.le (sub_le_self _ lo))
  refine ⟨valid,?_⟩
  rw [expired_parameter valid,hitProb,neg_neg,Real.exp_log pos]; ring

variable [DecidableEq V]
omit [Nonempty V] in
/-- Every vertex hit by the deterministic test before (or at) stopping stays
    active in the terminal physical trace, including threshold-two vertices. -/
theorem clock_passage_hits {E : Type*} [Fintype E] [DecidableEq E]
    (owner : E → V) (R : V → ℕ) (S : Finset V) (time : E → ℝ)
    (pos : ∀ e,0<time e) (inj : Function.Injective time) {τ u : ℝ} {s c p}
    (path : Journey owner R S time 0 univ ∅ τ s c p) (before : u≤τ) :
    active owner R S (expiredSet time u)⊆active owner R S c := by
  have final := (journey_times owner R S time pos inj path ClockTrace.start).2.2.1
  have state := mark_state owner R S time pos inj final
  have eq := (latent_agreement owner R S time state le_rfl (fun e he _ => state.ahead e he)).1
  rw [←eq]
  exact active_mono owner R S (fun e he => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp he).2).trans before⟩)

end GTAll.Endpoints
