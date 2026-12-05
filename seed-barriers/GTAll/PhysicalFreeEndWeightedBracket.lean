import GTAll.PhysicalQuadraticPaths
import GTAll.PhysicalOriginalRandomRank
namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Pairing GTAll.ClockQueue

theorem physical_exp_jump_primitives :
    (∀ u : ℝ,HasDerivAt (fun x : ℝ => -Real.exp (2*x)) (-2*Real.exp (2*u)) u) ∧
    (∀ u : ℝ,HasDerivAt (fun x : ℝ => Real.exp (4*x)) ((-2*Real.exp (2*u))^2) u) := by
  constructor
  · intro u
    convert ((((hasDerivAt_id u).const_mul (2:ℝ)).exp).neg) using 1
    dsimp
    ring
  · intro u
    convert (((hasDerivAt_id u).const_mul (4:ℝ)).exp) using 1
    dsimp only [id_eq]
    rw [show 4*u=2*u+2*u by ring,Real.exp_add]
    ring

theorem physical_random_stop_free_end_bracket {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V) :
    let n := k+1
    let valid := reserve_valid owner R seed
    let pairs := rankPairs (reserveEnd owner R seed) (addMark owner R seed) valid n ∅ (Function.Embedding.refl _)
    let H := fun r => stoppedPairCount owner R seed ∅ (pairs r)
    let S := fun r => univ.filter (fun i : Fin n => i.val<H r)
    let Q := (rankLaw n).prod (waitingVectorLaw n)
    let filtration := rankSectionFiltration (fun r => rankCalendarFiltration n (H r))
    let M := fun (t : NNReal) (p : RankTape n × (Fin n → ℝ)) => ∑ i ∈ S p.1,
      weightedAtRank (fun x => -2*Real.exp (2*x)) (fun x => -Real.exp (2*x)) i t p.2
    let B := fun (t : NNReal) (p : RankTape n × (Fin n → ℝ)) => -(∑ i ∈ S p.1,negBracketAtRank (fun x => Real.exp (4*x)) i t p.2)
    ∃ U : (Fin (endCount n) → ℝ) → RankTape n × (Fin n → ℝ),
      MeasurePreserving U (clockProduct (endCount n)) Q ∧
      Martingale M filtration Q ∧ Martingale (fun t p => (M t p)^2-B t p) filtration Q ∧
      (∀ p,B 0 p=0 ∧ Continuous (fun t => B t p) ∧ Monotone (fun t => B t p)) ∧
      ∀ᵐ w ∂clockProduct (endCount n),∀ t : ℝ,
        let p := activePrefix owner R seed n ∅ (priorityList (Tuple.sort w))
        readGapPrefix t (((pairs (U w).1).zip (List.ofFn (U w).2)).take (H (U w).1))=
          withGaps w 0 (p.takeWhile (fun e => decide (w e.2≤t))) := by
  intro n valid pairs H S Q filtration M B
  obtain ⟨U,law,_,agree⟩ := original_random_rank_compensated_count k owner R seed
  obtain ⟨df,dg⟩ := physical_exp_jump_primitives
  have cg : Continuous (fun x : ℝ => -2*Real.exp (2*x)) := by fun_prop
  refine ⟨U,law,weighted_at_random_physical_rank k H cg df,?_,fun p => calendar_bracket_paths (S p.1) p.2 dg,agree⟩
  simpa only [M,B,sub_neg_eq_add] using random_physical_rank_quadratic_compensation k H cg df dg
end GTAll.Clocks
