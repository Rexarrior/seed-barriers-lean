import GTAll.ThreeMarkTail
import GTAll.ClockTerminalEvents

namespace GTAll.Endpoints
open Finset MeasureTheory GTAll.Marks GTAll.Clocks GTAll.ClockQueue GTAll.ClockMargins GTAll.HitTimes
set_option autoImplicit false

/-- Both endpoint tests on possibly heterogeneous independent count/threshold pairs. -/
def pairLevel (j : ℕ) (w : ℕ × ℕ) := decide (j≤w.1 ∧ w.2=j)

theorem terminal_tests {V : Type*} [Fintype V] [Nonempty V]
    (B ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (B i)] [∀ i,IsProbabilityMeasure (ν i)] (j : ℕ) {e : ℝ} (ep : 0<e) :
    let P := fun i => (B i).prod (ν i)
    let M := ∑ i,(P i).real {w | w.1<w.2}
    let T := ∑ i,(ν i).real {j}*(B i).real (Set.Ici j)
    (Measure.pi P).real {w | M+e<countTrue (fun _ => pairMiss) w ∨ countTrue (fun _ => pairLevel j) w<T-e}≤
      2*Real.exp (-2*e^2/(Fintype.card V:ℝ)) := by
  let P := fun i => (B i).prod (ν i)
  have a : expectedCount P (fun _ => pairMiss)=∑ i,(P i).real {z | z.1<z.2} := by simp [expectedCount,pairMiss,P]
  have b : expectedCount P (fun _ => pairLevel j)=∑ i,(ν i).real {j}*(B i).real (Set.Ici j) := by
    have box : {z | pairLevel j z=true}=Set.Ici j ×ˢ ({j}:Set ℕ) := by ext z; simp [pairLevel]
    simp only [expectedCount,P,box,measureReal_prod_prod]; apply sum_congr rfl; intro i _; ring
  dsimp only; rw [←a,←b]
  exact endpoint_pair P _ _ (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _) ep

theorem iid_level_mean {V : Type*} [Fintype V] [Nonempty V] (B : V → Measure ℕ) [∀ i,IsProbabilityMeasure (B i)] (q : ℝ) (j : ℕ) :
    (∑ i,q*(B i).real (Set.Ici j))/(Fintype.card V:ℝ)=q*(1-(∑ i,(B i).real {x | x<j})/(Fintype.card V:ℝ)) := by
  have h (i : V) : (B i).real (Set.Ici j)=1-(B i).real {x | x<j} := by
    have eq : Set.Ici j=({x : ℕ | x<j})ᶜ := by ext x; simp
    rw [eq,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
  have np : 0<(Fintype.card V:ℝ) := by positivity
  simp_rw [h]; rw [←mul_sum,sum_sub_distrib]; simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  field_simp

theorem sample_level_endpoint {n : ℕ} [Nonempty (Fin n)] [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (d : Fin n → ℕ) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (u : ℝ) (j : ℕ) {e : ℝ} (ep : 0<e) :
    let M := ∑ i,((marksLaw (d i) u).prod (ν i)).real {x | x.1<x.2}
    let T := ∑ i,(ν i).real {j}*(marksLaw (d i) u).real (Set.Ici j)
    (inputLaw d ν a ha).real {w | M+e<countTrue (fun _ => pairMiss) (actualRows u w) ∨
      countTrue (fun _ => pairLevel j) (actualRows u w)<T-e}≤2*Real.exp (-2*e^2/n) := by
  let B := fun i => marksLaw (d i) u
  haveI : IsProbabilityMeasure (lifetime.map (expired u)) := isProbabilityMeasure_map (expired_measurable u).aemeasurable
  haveI (i : Fin n) : IsProbabilityMeasure (B i) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let A := {w : Fin n → ℕ × ℕ | (∑ i,((B i).prod (ν i)).real {x | x.1<x.2})+e<countTrue (fun _ => pairMiss) w ∨
      countTrue (fun _ => pairLevel j) w<(∑ i,(ν i).real {j}*(B i).real (Set.Ici j))-e}
  have law := (clock_test_law d u ν).comp (lift_clocks (deg:=d) a ha ν)
  have mass := law.measureReal_preimage (s:=A) A.to_countable.measurableSet.nullMeasurableSet
  exact mass.le.trans (by simpa only [Fintype.card_fin] using terminal_tests B ν j ep)

theorem actual_level_hits {n k : ℕ} {d : Fin n → ℕ} (idx : Fin (endCount k) ≃ (Σ i,Fin (d i)))
    (z : ClockInput d) (u : ℝ) (T : Finset (Fin n)) (j : ℕ)
    (reach : active (fun e => (idx e).1) z.1.2 z.1.1 (expiredSet (originalTime idx z.2) u)⊆T) :
    countTrue (fun _ => pairLevel j) (actualRows u z)≤((T.filter (fun i => z.1.2 i=j)).card:ℝ) := by
  classical
  have score : countTrue (fun _ => pairLevel j) (actualRows u z)=
      (univ.filter (fun i => pairLevel j (actualRows u z i)=true)).card := by simp [countTrue]
  rw [score]; apply Nat.cast_le.mpr; apply card_le_card
  intro i hi
  have h : j≤ringCount u (z.2 i) ∧ z.1.2 i=j := of_decide_eq_true (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨reach ?_,h.2⟩
  apply mem_union_right; apply mem_filter.mpr
  exact ⟨mem_univ _,by rw [h.2,(clock_row_identities idx z.2 u i).2]; exact h.1⟩
end GTAll.Endpoints
