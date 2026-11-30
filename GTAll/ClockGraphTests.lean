import GTAll.ClockTerminalEvents
import GTAll.PrescribedGraphTransfer

namespace GTAll.ClockMargins
open Finset MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.GraphPorts GTAll.Endpoints
set_option autoImplicit false

noncomputable def graphTerminal {n : ℕ} (g : SimpleGraph (Fin n)) (R : Fin n → ℕ) (S : Finset (Fin n)) :
    Finset (Fin n) := by classical exact GTAll.closure g R S

/-- Every simple completion in the original unconditioned experiment obeys
    the two cardinal tests simultaneously for all possible terminal graphs. -/
theorem simple_terminal_tests {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a)
    (pos : ∀ i,0<deg i) :
    let owner := fun v => (idx v).1
    ∀ᵐ z ∂inputLaw deg ν a ha,∀ (g : DegreeGraphs owner),
      pairMate (allPairs owner z.1.2 z.1.1 k (originalTime idx z.2))∈graphMates owner g.val → ∀ u : ℝ,
      let T := graphTerminal g.val z.1.2 z.1.1
      let row := actualRows u z
      (stopped idx z≤u → (T.card:ℝ)≤a+countTrue (fun _ => fun w : ℕ × ℕ => decide (w.2≤w.1)) row) ∧
      (u≤stopped idx z → (n:ℝ)-T.card≤countTrue (fun _ => pairMiss) row ∧ countTrue (fun _ => pairTwo) row≤T.card) := by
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
  have eqs := cardinal_tests idx z u (graphTerminal g.val z.1.2 z.1.1)
  exact ⟨fun before => by simpa only [cardinal] using eqs.1 (tests.1 before),fun after => eqs.2 (tests.2 after)⟩

end GTAll.ClockMargins
