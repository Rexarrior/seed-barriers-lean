import GTAll.TwoSidedRanks
import GTAll.MarkTheorem

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype MeasureTheory GTAll.Marks

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem early_rank_maximum (p : X → ℝ) (non : ∀ x,0≤p x) (one : ∑ x,p x=1)
    (s : ℕ → Finset X) (mono : Monotone s) (H : ℕ) {e : ℝ} (ep : 0<e) :
    e^2*(∑ w : I → X,if ∃ t≤H,e≤|aggregate p (s t) w| then weight p w else 0)≤
      4*Fintype.card I*mass p (s H) := by
  classical
  have q0 : 0≤mass p (s H) := sum_nonneg (fun x _ => non x)
  by_cases small : mass p (s H)≤1/2
  · apply (forward_maximal p non one s mono H (by linarith) ep).trans
    apply (div_le_iff₀ (by linarith : 0<1-mass p (s H))).mpr
    have l : 1≤4*(1-mass p (s H)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left l (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) q0)]
  · apply (global_rank_maximum p non one s mono H ep).trans
    nlinarith [mul_le_mul_of_nonneg_left (show 2≤4*mass p (s H) by linarith) (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

variable [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem atomic_sum (A : Finset (I → X)) :
    (Measure.pi (fun _ : I => μ)).real (A:Set (I → X))=∑ w∈A,weight (fun x => μ.real {x}) w := by
  rw [←sum_measureReal_singleton (μ:=Measure.pi (fun _ : I => μ))]
  apply Finset.sum_congr rfl; intro w _
  change ((Measure.pi (fun _ : I => μ)) {w}).toReal=_
  rw [←Set.univ_pi_singleton,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

/-- The finite weighted maximal estimates interpreted as actual iid product
    probabilities, with the original paper's constants (and spare margin). -/
theorem rank_probability (s : ℕ → Finset X) (mono : Monotone s) (H : ℕ) {e : ℝ} (ep : 0<e) :
    let p := fun x => μ.real {x}
    let P := Measure.pi (fun _ : I => μ)
    let event := {w : I → X | ∃ t≤H,e< |aggregate p (s t) w|}
    P.real event≤16*Fintype.card I*mass p (s H)/e^2 ∧ P.real event≤8*Fintype.card I/e^2 := by
  classical
  let p := fun x => μ.real {x}
  have pos (x) : 0≤p x := measureReal_nonneg
  have one : ∑ x,p x=1 := by simp [p,sum_measureReal_singleton]
  let bad := univ.filter (fun w : I → X => ∃ t≤H,e≤|aggregate p (s t) w|)
  have prob : (Measure.pi (fun _ : I => μ)).real {w : I → X | ∃ t≤H,e< |aggregate p (s t) w|}≤
      ∑ w : I → X,if ∃ t≤H,e≤|aggregate p (s t) w| then weight p w else 0 := by
    apply (measureReal_mono (s₂:=(bad:Set _)) ?_).trans_eq
    · rw [atomic_sum]; simp [bad,sum_filter,p]
    · rintro w ⟨t,ht,h⟩; exact mem_filter.mpr ⟨mem_univ _,t,ht,h.le⟩
  have early := early_rank_maximum (I:=I) p pos one s mono H ep
  have global := global_rank_maximum (I:=I) p pos one s mono H ep
  have q0 : 0≤mass p (s H) := sum_nonneg (fun x _ => pos x)
  constructor
  · apply prob.trans ((le_div_iff₀ (sq_pos_of_pos ep)).mpr ?_)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) q0]
  · apply prob.trans ((le_div_iff₀ (sq_pos_of_pos ep)).mpr ?_); linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

end GTAll.HitTimes
