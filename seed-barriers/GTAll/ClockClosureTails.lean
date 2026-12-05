import GTAll.ClockGraphTests
import GTAll.ClockEarlyCount

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.GraphPorts GTAll.Endpoints
set_option autoImplicit false
variable {n k : ℕ} [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))

noncomputable def earlyCoefficient (C L : ℝ) := (Real.exp 1-1)*(2*C*L+2*L^2)+1

omit [Nonempty (Fin n)] in
theorem sample_early (a : ℕ) (ha : a≤Fintype.card (Fin n)) {u d L C : ℝ} (d1 : 1≤d) (u0 : 0≤u)
    (cp : 0≤C) (small : hitProb u≤L/d^3) (degrees : ∀ i,(deg i:ℝ)≤2*d)
    (zero : ∀ i,(ν i).real {0}=0) (ones : ∀ i,(ν i).real {1}≤C/d) :
    (inputLaw deg ν a ha).real {w | earlyCoefficient C L*((n:ℝ)/d^3)≤
      countTrue (fun _ => fun t : ℕ × ℕ => decide (t.2≤t.1)) (actualRows u w)}≤Real.exp (-(n/d^3)) := by
  let P := Measure.pi (fun i => clockRowLaw (deg i) (ν i))
  let f := fun i (w : (Fin (deg i) → ℝ) × ℕ) => decide (w.2≤ringCount u w.1)
  let E := {w | earlyCoefficient C L*((n:ℝ)/d^3)≤countTrue f w}
  have law := lift_clocks (deg:=deg) a ha ν
  have le := (Measure.le_map_apply law.aemeasurable E).trans_eq (congrArg (fun m => m E) law.map_eq)
  apply (ENNReal.toReal_mono (measure_ne_top P E) le).trans
  simpa only [Fintype.card_fin] using clock_early_count deg ν d1 u0 cp small degrees zero ones

variable [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]

noncomputable def graphLaw (a : ℕ) (ha : a≤Fintype.card (Fin n)) :=
  ((seeds (V:=Fin n) a ha).prod (Measure.pi ν)).prod (PMF.uniformOfFintype (DegreeGraphs (fun e => (idx e).1))).toMeasure

instance graph_probability (a : ℕ) (ha : a≤Fintype.card (Fin n)) :
    IsProbabilityMeasure (graphLaw deg ν idx a ha) := by unfold graphLaw; infer_instance

omit [Nonempty (Fin n)] in
theorem lower_graph_tail (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (pos : ∀ i,0<deg i)
    {t d L C p : ℝ} (d1 : 1≤d) (tp : 0≤t) (Cp : 0≤C) (small : hitProb t≤L/d^3)
    (degrees : ∀ i,(deg i:ℝ)≤2*d) (zero : ∀ i,(ν i).real {0}=0) (ones : ∀ i,(ν i).real {1}≤C/d)
    (stop : (inputLaw deg ν a ha).real {x | t≤stopped idx x}≤p) :
    mass (fun e => (idx e).1) k*(graphLaw deg ν idx a ha).real
      {x | a+earlyCoefficient C L*(n/d^3)<(graphTerminal x.2.val x.1.2 x.1.1).card}≤p+Real.exp (-(n/d^3)) := by
  classical
  let owner := fun e => (idx e).1
  let bad : Set ((Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs owner) :=
    {x | a+earlyCoefficient C L*(n/d^3)<(graphTerminal x.2.val x.1.2 x.1.1).card}
  let P := inputLaw deg ν a ha
  let A := {z | t≤stopped idx z}
  let B : Set (ClockInput deg) := {z | earlyCoefficient C L*(n/d^3)≤countTrue (fun _ => fun t : ℕ × ℕ => decide (t.2≤t.1)) (actualRows t z)}
  have tr := indexed_graph_transfer (endCount_eq k) deg idx ((seeds a ha).prod (Measure.pi ν)) Prod.snd Prod.fst bad
  apply tr.ge.trans
  apply le_trans _ ((measureReal_union_le (μ:=P) A B).trans (add_le_add stop (sample_early deg ν a ha d1 tp Cp small degrees zero ones)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [simple_terminal_tests deg idx ν a ha ap pos] with z tests
  rintro ⟨g,badG,matchG⟩
  by_cases delay : t≤stopped idx z
  · exact Or.inl delay
  · have card := (tests g matchG t).1 (le_of_not_ge delay)
    change a+earlyCoefficient C L*(n/d^3)<(graphTerminal g.val z.1.2 z.1.1).card at badG
    exact Or.inr (by dsimp [B]; linarith only [card,badG])

theorem upper_graph_tail (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (pos : ∀ i,0<deg i)
    {u e p : ℝ} (ep : 0<e) (passage : (inputLaw deg ν a ha).real {x | stopped idx x≤u}≤p) :
    let M := ∑ i,((marksLaw (deg i) u).prod (ν i)).real {v | v.1<v.2}
    let T := ∑ i,(ν i).real {2}*(marksLaw (deg i) u).real (Set.Ici 2)
    mass (fun v => (idx v).1) k*(graphLaw deg ν idx a ha).real
      {x | M+e<(n:ℝ)-(graphTerminal x.2.val x.1.2 x.1.1).card ∨
        ((graphTerminal x.2.val x.1.2 x.1.1).card:ℝ)<T-e}≤p+2*Real.exp (-2*e^2/n) := by
  classical
  let owner := fun v => (idx v).1
  let M := ∑ i,((marksLaw (deg i) u).prod (ν i)).real {v | v.1<v.2}
  let T := ∑ i,(ν i).real {2}*(marksLaw (deg i) u).real (Set.Ici 2)
  let bad : Set ((Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs owner) :=
    {x | M+e<(n:ℝ)-(graphTerminal x.2.val x.1.2 x.1.1).card ∨ ((graphTerminal x.2.val x.1.2 x.1.1).card:ℝ)<T-e}
  let P := inputLaw deg ν a ha
  let A := {z | stopped idx z≤u}
  let B : Set (ClockInput deg) := {z | M+e<countTrue (fun _ => pairMiss) (actualRows u z) ∨ countTrue (fun _ => pairTwo) (actualRows u z)<T-e}
  have tr := indexed_graph_transfer (endCount_eq k) deg idx ((seeds a ha).prod (Measure.pi ν)) Prod.snd Prod.fst bad
  apply tr.ge.trans
  apply le_trans _ ((measureReal_union_le (μ:=P) A B).trans (add_le_add passage (sample_endpoint (deg:=deg) a ha ν u ep)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [simple_terminal_tests deg idx ν a ha ap pos] with z tests
  rintro ⟨g,badG,matchG⟩
  by_cases early : stopped idx z≤u
  · exact Or.inl early
  · have card := (tests g matchG u).2 (le_of_not_ge early)
    change M+e<(n:ℝ)-(graphTerminal g.val z.1.2 z.1.1).card ∨ ((graphTerminal g.val z.1.2 z.1.1).card:ℝ)<T-e at badG
    exact Or.inr (badG.imp (fun h => h.trans_le card.1) (fun h => card.2.trans_lt h))

end GTAll.ClockMargins
