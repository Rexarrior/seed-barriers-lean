import GTAll.PrescribedRegularNoSmallResidual
import GTAll.PrescribedRegularThresholdMaximum
namespace GTAll.Prescribed
open Set Finset MeasureTheory Filter Topology Real GTAll.GraphPorts
open Classical

/-- Price of the difference between reaching the near-full integer target
and full closure. The same graph, threshold vector and actual seed set are
used for both events, and the bound is independent of the seed law. -/
theorem original_regular_near_full_gap (n d cap : ℕ) (r : ℝ) (rn : 0≤r)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (σ : Measure (Finset (Fin n))) [IsProbabilityMeasure σ]
    [Fintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [Nonempty (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [MeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [DiscreteMeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))] :
    let Q := (PMF.uniformOfFintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))).toMeasure
    let R := Measure.pi (fun _ : Fin n => ν)
    let P := (σ.prod R).prod Q
    let B := {G : DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n) | ∃ h : Fin n → ℕ,
      (∀ x,h x≤cap) ∧ ∃ S : Finset (Fin n),(GTAll.closure G.val h S)ᶜ.Nonempty ∧ ((GTAll.closure G.val h S)ᶜ.card:ℝ)≤r}
    let T (w : (Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n)) := GTAll.closure w.2.val w.1.2 w.1.1
    0≤P.real {w | ⌈(n:ℝ)-r⌉₊≤(T w).card}-P.real {w | (T w).card=n} ∧
      P.real {w | ⌈(n:ℝ)-r⌉₊≤(T w).card}-P.real {w | (T w).card=n}≤n*ν.real (Ioi cap)+Q.real B := by
  classical
  intro Q R P B T
  let L := {w | ⌈(n:ℝ)-r⌉₊≤(T w).card}
  let H := {w | (T w).card=n}
  let C := {h : Fin n → ℕ | ∃ i,cap<h i}
  have nesting : H⊆L := by
    intro w full
    change ⌈(n:ℝ)-r⌉₊≤(T w).card
    rw [show (T w).card=n from full]
    exact Nat.ceil_le.mpr (sub_le_self _ rn)
  let fail := ((Set.univ : Set (Finset (Fin n))) ×ˢ C) ×ˢ (Set.univ : Set (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n)))
  let graphBad := (Set.univ : Set (Finset (Fin n) × (Fin n → ℕ))) ×ˢ B
  have cover : L \ H ⊆ fail ∪ graphBad := by
    intro w hw
    by_cases violation : w.1.2∈C
    · exact Or.inl ⟨⟨Set.mem_univ _,violation⟩,Set.mem_univ _⟩
    · have hard (i) : w.1.2 i≤cap := le_of_not_gt (fun h => violation ⟨i,h⟩)
      have size : (T w).card≤n := by simpa only [Fintype.card_fin] using card_le_univ (T w)
      have ne : (T w).card≠n := hw.2
      have comp : (T w)ᶜ.card=n-(T w).card := by rw [card_compl,Fintype.card_fin]
      have pos : (T w)ᶜ.Nonempty := card_pos.mp (by rw [comp]; omega)
      have bound := Nat.ceil_le.mp (show ⌈(n:ℝ)-r⌉₊≤(T w).card from hw.1)
      have small : ((T w)ᶜ.card:ℝ)≤r := by rw [comp,Nat.cast_sub size]; linarith only [bound]
      exact Or.inr ⟨Set.mem_univ _,w.1.2,hard,w.1.1,pos,small⟩
  have label : P.real fail=R.real C := by
    simp only [P,fail,measureReal_prod_prod,measureReal_univ_eq_one,one_mul,mul_one]
  have graph : P.real graphBad=Q.real B := by
    simp only [P,graphBad,measureReal_prod_prod,measureReal_univ_eq_one,one_mul]
  refine ⟨sub_nonneg.mpr (measureReal_mono nesting),?_⟩
  change P.real L-P.real H≤_
  rw [←measureReal_diff nesting MeasurableSet.of_discrete]
  apply (measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)
  rw [label,graph]
  exact add_le_add_right (physical_threshold_maximum_tail ν cap) _
end GTAll.Prescribed
