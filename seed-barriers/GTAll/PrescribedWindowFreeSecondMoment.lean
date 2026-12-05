import GTAll.PrescribedWindowFreePrice
import GTAll.PrescribedWindowFreeTrace
import GTAll.PrescribedWindowTailIntegration
import GTAll.RawHistoryEvents

namespace GTAll.ClockMargins
open MeasureTheory Set GTAll.Clocks GTAll.Pairing GTAll.ClockQueue
set_option maxHeartbeats 1400000

private theorem prefix_budget {E V : Type*} [DecidableEq E] [Fintype E] [Nonempty E]
    [DecidableEq V] [Fintype V] (owner : E → V) (R : V → ℕ) (S : Finset V) (k : ℕ) (b : Finset E) (l : List E) :
    (activePrefix owner R S k b l).length≤k := by
  induction k generalizing b l with
  | zero => simp [activePrefix]
  | succ k ih =>
    classical
    rw [activePrefix]
    split
    · split
      · simp
      · simpa only [List.length_cons] using Nat.succ_le_succ (ih _ _)
    · simp

private noncomputable def fixedFreeMaximum {N : ℕ} (r : ℝ) (p : List (Fin N × Fin N)) (w : Fin N → ℝ) :=
  sSup ((fun u => |traceFreeValue N w p u|) '' Icc 0 (min r (finish w 0 p)))

private theorem fixed_free_measurable {N : ℕ} (r : ℝ) (p : List (Fin N × Fin N)) :
    Measurable (fixedFreeMaximum r p) :=
  stopped_trace_measurable (M:=(N:ℝ)) (Nat.cast_nonneg _) p (fun w => min r (finish w 0 p))
    (measurable_const.min (finish_measurable p (fun _ => 0) measurable_const))

private theorem sorted_free_measurable {N : ℕ} (r : ℝ) (pick : Equiv.Perm (Fin N) → List (Fin N × Fin N)) :
    Measurable (fun w : Fin N → ℝ => fixedFreeMaximum r (pick (Tuple.sort w)) w) := by
  intro A mA
  exact rank_sections (fun q => fixedFreeMaximum r (pick q) ⁻¹' A)
    (fun q => fixed_free_measurable r (pick q) mA)

private theorem original_free_section {n k : ℕ} [Nonempty (Fin (endCount k))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (r : ℝ)
    (v : Finset (Fin n) × (Fin n → ℕ)) :
    Measurable (fun x : ∀ i,Fin (deg i) → ℝ => freeEndMaximum deg idx r (v,x)) := by
  let pick := fun q => activePrefix (fun e => (idx e).1) v.2 v.1 k ∅ (priorityList q)
  exact (sorted_free_measurable r pick).comp (original_law deg idx).measurable

/-- Original stopped physical supremum is Borel measurable in all original random
inputs, including the choice of the priority permutation and of the seed set. -/
theorem free_end_maximum_measurable {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (r : ℝ) :
    Measurable (freeEndMaximum deg idx r) := by
  intro A mA
  let E (v : Finset (Fin n) × (Fin n → ℕ)) := (fun x => freeEndMaximum deg idx r (v,x)) ⁻¹' A
  have eq : freeEndMaximum deg idx r ⁻¹' A = ⋃ v,({v} : Set (Finset (Fin n) × (Fin n → ℕ))) ×ˢ E v := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨z.1,Set.mem_singleton z.1,hz⟩
    · intro hz
      obtain ⟨v,first,second⟩ := mem_iUnion.mp hz
      have same : z.1=v := first
      subst v
      exact second
  rw [eq]
  exact MeasurableSet.iUnion (fun v => (measurableSet_singleton v).prod (original_free_section deg idx r v mA))

/-- Moment part of eq:pw-free. The constant depends only on the fixed horizon
U. Both random and degenerate seed budgets are included; integration uses the
original exact seed sample, threshold marks and clocks through physical extinction. -/
theorem free_end_maximum_second_moment {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (ν : Fin n → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {r U : ℝ} (rn : 0≤r) (ru : r≤U) :
    let μ := inputLaw deg ν a ha
    let V := freeEndMaximum deg idx r
    Integrable (fun z => (V z)^2) μ ∧
    (∫ z,(V z)^2 ∂μ)≤(2*exponentialSquarePrice*(16*Real.exp (4*U))^2)*((endCount k:ℝ)*r+1) := by
  intro μ V
  let M := (endCount k:ℝ)
  let m := M*r
  let c := 16*Real.exp (4*U)
  let h := c*(Real.sqrt m+1)
  have mp : 0≤M := Nat.cast_nonneg _
  have mn : 0≤m := mul_nonneg mp rn
  have c1 : 1≤c := by
    have s := Real.one_le_exp_iff.mpr (by linarith : 0≤4*U)
    dsimp [c]; linarith
  have h1 : 1≤h := one_le_mul_of_one_le_of_one_le c1 (by linarith [Real.sqrt_nonneg m])
  have rangeV (z : ClockInput deg) : V z∈Icc 0 (2*M+2*k+1) := by
    let w := originalTime idx z.2
    let p := activePrefix (fun v => (idx v).1) z.1.2 z.1.1 k ∅ (priorityList (Tuple.sort w))
    let A := (fun u => |traceFreeValue M w p u|) '' Icc 0 (min r (finish w 0 p))
    change sSup A∈Icc 0 (2*M+2*k+1)
    have len : (p.length:ℝ)≤k := by exact_mod_cast prefix_budget _ _ _ _ _ _
    have cap (y : ℝ) (hy : y∈A) : y≤2*M+2*k+1 := by
      obtain ⟨u,hu,rfl⟩ := hy
      linarith only [trace_free_bound mp w p hu.1,len]
    by_cases non : A.Nonempty
    · have top := csSup_le non cap
      obtain ⟨y,hy⟩ := non
      have included := le_csSup (show BddAbove A from ⟨_,cap⟩) hy
      obtain ⟨u,_,eq⟩ := hy
      have y0 : 0≤y := eq ▸ abs_nonneg _
      exact ⟨y0.trans included,top⟩
    · rw [not_nonempty_iff_eq_empty.mp non,Real.sSup_empty]
      exact ⟨le_rfl,by positivity⟩
  have T := normalized_tail_second_moment μ V (free_end_maximum_measurable deg idx r)
    (fun z => (rangeV z).1) ⟨_,fun z => (rangeV z).2⟩ h1
    (fun t ht => free_end_normalized_tail deg idx ν a ha rn ru ht)
  have exp0 : 0≤exponentialSquarePrice := by
    unfold exponentialSquarePrice
    have nn := tsum_nonneg (fun j : ℕ => show 0≤((j:ℝ)^2+1)*Real.exp (-1)^j by positivity)
    linarith
  have scale : (Real.sqrt m+1)^2≤2*(m+1) := by
    nlinarith [Real.sq_sqrt mn,sq_nonneg (Real.sqrt m-1)]
  refine ⟨T.1,T.2.trans ?_⟩
  have paid := mul_le_mul_of_nonneg_left scale (mul_nonneg exp0 (sq_nonneg c))
  change exponentialSquarePrice*(c*(Real.sqrt m+1))^2≤(2*exponentialSquarePrice*c^2)*(m+1)
  linarith only [paid]

end GTAll.ClockMargins
