import GTAll.PhysicalPredictableOriginalBracket
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue

theorem number_of_original_rings {E : Type*} (g : E → ℝ) (p : List (E × E)) (t : ℝ) :
    (p.map (fun e => if g e.2≤t then (1:ℝ) else 0)).sum=(ringsBy g p t:ℝ) := by
  induction p with
  | nil => simp [ringsBy]
  | cons e p ih => by_cases hit : g e.2≤t <;> simp [ringsBy,hit,add_comm] at ih ⊢ <;> linarith

theorem original_counting_intensity {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V) :
    let n := k+1
    let P := clockProduct (endCount n)
    let f := markedRingFiltration owner R seed n
    let J := fun (t : NNReal) (w : Fin (endCount n) → ℝ) =>
      (ringsBy w (activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))) t:ℝ)
    ∃ A : NNReal → (Fin (endCount n) → ℝ) → ℝ,
      Measurable[physicalPredictableSpace f] (fun p : NNReal × (Fin (endCount n) → ℝ) => A p.1 p.2) ∧
      Martingale (fun t w => J t w-A t w) f P ∧
      ∀ᵐ w ∂P,(∀ t,A t w=∫ x in (0:ℝ)..min (t:ℝ) (haltTime owner R seed n w),
          (endCount n:ℝ)-1-2*ringsBefore w (activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))) x) ∧
        A 0 w=0 ∧ Continuous (fun t => A t w) ∧ Monotone (fun t => A t w) := by
  intro n P f J
  have d : ∀ x : ℝ,HasDerivAt id ((fun _ : ℝ => (1:ℝ)) x) x := hasDerivAt_id
  have dc : ∀ x : ℝ,HasDerivAt id (((fun _ : ℝ => (1:ℝ)) x)^2) x := by simpa using d
  obtain ⟨M,A,mart,_,pr,ad,path⟩ := original_predictable_weighted_bracket k owner R seed continuous_const d dc
  have aj : Adapted f J := physical_pairing_count_adapted owner R seed n
  refine ⟨A,pr,martingale_adapted_indistinguishable P f mart (fun t => (aj t).sub (ad t)) ?_,?_⟩
  · filter_upwards [path] with w hw
    intro t
    obtain ⟨mm,aa⟩ := hw.1 t
    rw [mm,aa]
    simp only [actualJumpPay,number_of_original_rings,one_pow,J,n]
  · filter_upwards [path] with w hw
    exact ⟨fun t => by simpa only [actualExposure,one_pow,one_mul] using (hw.1 t).2, hw.2⟩
end GTAll.Clocks
