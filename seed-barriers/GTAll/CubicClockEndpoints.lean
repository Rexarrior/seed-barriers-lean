import GTAll.ThresholdEndpoints
import GTAll.ClockClosureTails
import GTAll.CubicEarlyCount

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.GraphPorts GTAll.Endpoints
set_option autoImplicit false

theorem simple_terminal_sets {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a)
    (pos : ∀ i,0<deg i) :
    let owner := fun v => (idx v).1
    ∀ᵐ z ∂inputLaw deg ν a ha,∀ (g : DegreeGraphs owner),
      pairMate (allPairs owner z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates owner g.val → ∀ u : ℝ,
      let T := graphTerminal g.val z.1.2 z.1.1
      let H := active owner z.1.2 z.1.1 (expiredSet (originalTime idx z.2) u)
      (stopped idx z≤u → T⊆H) ∧ (u≤stopped idx z → H⊆T) := by
  classical
  let owner := fun v => (idx v).1
  let C := Measure.pi (fun i => Measure.pi (fun _ : Fin (deg i) => lifetime))
  let S := seeds (V:=Fin n) a ha
  let R := Measure.pi ν
  have all : ∀ᵐ x ∂C,∀ (r : Fin n → ℕ) (s : Finset (Fin n)),(∃ e,owner e∈s) → ∀ u : ℝ,
      let w := originalTime idx x
      let f := pairMate (allPairs owner r s k w)
      let τ := haltTime owner r s k w
      ∀ (simple : SimpleEnds owner f),
      let T := graphTerminal (matchGraph owner f (output_is_pairing owner r s k (endCount_eq k) w).1 simple) r s
      (τ≤u → T⊆active owner r s (expiredSet w u)) ∧ (u≤τ → active owner r s (expiredSet w u)⊆T) := by
    apply ae_all_iff.mpr; intro r
    apply ae_all_iff.mpr; intro s
    by_cases h : ∃ e,owner e∈s
    · filter_upwards [(original_law deg idx).quasiMeasurePreserving.tendsto_ae
        (simple_closure_at_test owner r s k (endCount_eq k) h)] with x state
      intro _ u
      dsimp only; intro simple
      exact state u simple
    · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)
  have lab := (Measure.quasiMeasurePreserving_fst (μ:=S) (ν:=R)).tendsto_ae (seeds_card_ae a ha)
  have seed := (Measure.quasiMeasurePreserving_fst (μ:=S.prod R) (ν:=C)).tendsto_ae lab
  have clock := (Measure.quasiMeasurePreserving_snd (μ:=S.prod R) (ν:=C)).tendsto_ae all
  dsimp only
  filter_upwards [seed,clock] with z cardinal state
  change z.1.1.card=a at cardinal
  intro g mem u
  let w := originalTime idx z.2
  let f := pairMate (allPairs owner z.1.2 z.1.1 k w)
  obtain ⟨_,sp,adj⟩ := (show GTAll.Pairing.Mate univ f ∧ SimpleEnds owner f ∧
      ∀ i j,g.val.Adj i j ↔ ∃ e,owner e=i ∧ owner (f e)=j from by simpa only [graphMates,mem_filter,mem_univ,true_and] using mem)
  obtain ⟨v,hv⟩ := card_pos.mp (ap.trans_eq cardinal.symm)
  have inc : ∃ e,owner e∈z.1.1 := ⟨idx.symm ⟨v,⟨0,pos v⟩⟩,by simpa [owner] using hv⟩
  have tests := state z.1.2 z.1.1 inc u sp
  have eq : g.val=matchGraph owner f (output_is_pairing owner _ _ k (endCount_eq k) w).1 sp := by
    ext i j; exact adj i j
  rw [←eq] at tests
  exact tests

variable {n k : ℕ} [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))

omit [Nonempty (Fin n)] in
theorem cubic_sample_early (a : ℕ) (ha : a≤Fintype.card (Fin n)) {u d L C : ℝ} (d1 : 1≤d) (u0 : 0≤u)
    (cp : 0≤C) (small : hitProb u≤L/d^2) (degrees : ∀ i,(deg i:ℝ)≤2*d)
    (zero : ∀ i,(ν i).real {0}=0) (ones : ∀ i,(ν i).real {1}≤C/d) :
    (inputLaw deg ν a ha).real {w | earlyCoefficient C L*((n:ℝ)/d^2)≤
      countTrue (fun _ => fun t : ℕ × ℕ => decide (t.2≤t.1)) (actualRows u w)}≤Real.exp (-(n/d^2)) := by
  let P := Measure.pi (fun i => clockRowLaw (deg i) (ν i))
  let f := fun i (w : (Fin (deg i) → ℝ) × ℕ) => decide (w.2≤ringCount u w.1)
  let E := {w | earlyCoefficient C L*((n:ℝ)/d^2)≤countTrue f w}
  have law := lift_clocks (deg:=deg) a ha ν
  have le := (Measure.le_map_apply law.aemeasurable E).trans_eq (congrArg (fun m => m E) law.map_eq)
  apply (ENNReal.toReal_mono (measure_ne_top P E) le).trans
  simpa only [Fintype.card_fin] using cubic_clock_early_count deg ν d1 u0 cp small degrees zero ones

variable [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]

omit [Nonempty (Fin n)] in
theorem cubic_lower_graph_tail (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (pos : ∀ i,0<deg i)
    {t d L C p : ℝ} (d1 : 1≤d) (tp : 0≤t) (Cp : 0≤C) (small : hitProb t≤L/d^2)
    (degrees : ∀ i,(deg i:ℝ)≤2*d) (zero : ∀ i,(ν i).real {0}=0) (ones : ∀ i,(ν i).real {1}≤C/d)
    (stop : (inputLaw deg ν a ha).real {x | t≤stopped idx x}≤p) :
    mass (fun e => (idx e).1) k*(graphLaw deg ν idx a ha).real
      {x | a+earlyCoefficient C L*(n/d^2)<(graphTerminal x.2.val x.1.2 x.1.1).card}≤p+Real.exp (-(n/d^2)) := by
  classical
  let owner := fun e => (idx e).1
  let bad : Set ((Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs owner) :=
    {x | a+earlyCoefficient C L*(n/d^2)<(graphTerminal x.2.val x.1.2 x.1.1).card}
  let P := inputLaw deg ν a ha
  let A := {z | t≤stopped idx z}
  let B : Set (ClockInput deg) := {z | earlyCoefficient C L*(n/d^2)≤countTrue (fun _ => fun t : ℕ × ℕ => decide (t.2≤t.1)) (actualRows t z)}
  have tr := indexed_graph_transfer (endCount_eq k) deg idx ((seeds a ha).prod (Measure.pi ν)) Prod.snd Prod.fst bad
  apply tr.ge.trans
  apply le_trans _ ((measureReal_union_le (μ:=P) A B).trans (add_le_add stop (cubic_sample_early deg ν a ha d1 tp Cp small degrees zero ones)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [simple_terminal_tests deg idx ν a ha ap pos] with z tests
  rintro ⟨g,badG,matchG⟩
  by_cases delay : t≤stopped idx z
  · exact Or.inl delay
  · have card := (tests g matchG t).1 (le_of_not_ge delay)
    change a+earlyCoefficient C L*(n/d^2)<(graphTerminal g.val z.1.2 z.1.1).card at badG
    exact Or.inr (by dsimp [B]; linarith only [card,badG])

theorem level_upper_graph_tail (j : ℕ) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (pos : ∀ i,0<deg i)
    {u e p : ℝ} (ep : 0<e) (passage : (inputLaw deg ν a ha).real {x | stopped idx x≤u}≤p) :
    let M := ∑ i,((marksLaw (deg i) u).prod (ν i)).real {v | v.1<v.2}
    let T := ∑ i,(ν i).real {j}*(marksLaw (deg i) u).real (Set.Ici j)
    mass (fun v => (idx v).1) k*(graphLaw deg ν idx a ha).real
      {x | M+e<(n:ℝ)-(graphTerminal x.2.val x.1.2 x.1.1).card ∨
        ((graphTerminal x.2.val x.1.2 x.1.1).card:ℝ)<T-e}≤p+2*Real.exp (-2*e^2/n) := by
  classical
  let owner := fun v => (idx v).1
  let M := ∑ i,((marksLaw (deg i) u).prod (ν i)).real {v | v.1<v.2}
  let T := ∑ i,(ν i).real {j}*(marksLaw (deg i) u).real (Set.Ici j)
  let bad : Set ((Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs owner) :=
    {x | M+e<(n:ℝ)-(graphTerminal x.2.val x.1.2 x.1.1).card ∨ ((graphTerminal x.2.val x.1.2 x.1.1).card:ℝ)<T-e}
  let P := inputLaw deg ν a ha
  let A := {z | stopped idx z≤u}
  let B : Set (ClockInput deg) := {z | M+e<countTrue (fun _ => pairMiss) (actualRows u z) ∨ countTrue (fun _ => pairLevel j) (actualRows u z)<T-e}
  have tr := indexed_graph_transfer (endCount_eq k) deg idx ((seeds a ha).prod (Measure.pi ν)) Prod.snd Prod.fst bad
  apply tr.ge.trans
  apply le_trans _ ((measureReal_union_le (μ:=P) A B).trans (add_le_add passage (sample_level_endpoint deg a ha ν u j ep)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [simple_terminal_tests deg idx ν a ha ap pos,simple_terminal_sets deg idx ν a ha ap pos] with z tests sets
  rintro ⟨g,badG,matchG⟩
  by_cases early : stopped idx z≤u
  · exact Or.inl early
  · have card := (tests g matchG u).2 (le_of_not_ge early)
    change M+e<(n:ℝ)-(graphTerminal g.val z.1.2 z.1.1).card ∨ ((graphTerminal g.val z.1.2 z.1.1).card:ℝ)<T-e at badG
    have cat := actual_level_hits idx z u (graphTerminal g.val z.1.2 z.1.1) j ((sets g matchG u).2 (le_of_not_ge early))
    have lower := cat.trans (Nat.cast_le.mpr (Finset.card_filter_le _ _))
    exact Or.inr (badG.imp (fun h => h.trans_le card.1) (fun h => lower.trans_lt h))

end GTAll.ClockMargins
