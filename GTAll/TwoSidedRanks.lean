import GTAll.ForwardMaximal

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

omit [DecidableEq I] in
theorem aggregate_compl (p : X → ℝ) (one : ∑ x,p x=1) (s : Finset X) (w : I → X) :
    aggregate p sᶜ w= -aggregate p s w := by
  have comp : mass p sᶜ=1-mass p s := by
    have h := sum_add_sum_compl s p
    unfold mass; rw [one] at h; linarith
  unfold aggregate; rw [←sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
  by_cases yes : w i∈s <;> simp [score,yes,comp]

/-- Supremum on the initial portion for which the marginal hit probability
    is at most a half, including when no observed time satisfies that bound. -/
theorem half_rank_maximum (p : X → ℝ) (non : ∀ x,0≤p x) (one : ∑ x,p x=1)
    (s : ℕ → Finset X) (mono : Monotone s) (H : ℕ) {e : ℝ} (ep : 0<e) :
    e^2*(∑ w : I → X,if ∃ t≤H,mass p (s t)≤1/2 ∧ e≤|aggregate p (s t) w| then weight p w else 0)≤Fintype.card I := by
  classical
  let good := (range (H+1)).filter (fun t => mass p (s t)≤1/2)
  by_cases existsT : good.Nonempty
  · let last := good.max' existsT
    have q : mass p (s last)≤1/2 := (mem_filter.mp (show last∈good from max'_mem good existsT)).2
    have tail := forward_maximal (I:=I) p non one s mono last (by linarith : mass p (s last)<1) ep
    apply le_trans _ (tail.trans ?_)
    · apply mul_le_mul_of_nonneg_left (sum_le_sum (fun w _ => ?_)) (sq_nonneg _)
      split
      next h =>
        obtain ⟨t,ht,qt,big⟩ := h
        have le : t≤last := le_max' good t (mem_filter.mpr ⟨mem_range.mpr (by omega),qt⟩)
        simp [show ∃ t≤last,e≤|aggregate p (s t) w| from ⟨t,le,big⟩]
      next =>
        split <;> first | exact prod_nonneg (fun _ _ => non _) | exact le_rfl
    · apply (div_le_iff₀ (by linarith : 0<1-mass p (s last))).mpr
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · have no (t : ℕ) (ht : t≤H) : ¬mass p (s t)≤1/2 := fun q =>
      existsT ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩⟩
    have fail (w : I → X) : ¬∃ t≤H,mass p (s t)≤1/2 ∧ e≤|aggregate p (s t) w| := by
      rintro ⟨t,ht,hq,_⟩; exact no t ht hq
    simp only [fail,if_false,sum_const_zero,mul_zero,Nat.cast_nonneg]

theorem global_rank_maximum (p : X → ℝ) (non : ∀ x,0≤p x) (one : ∑ x,p x=1)
    (s : ℕ → Finset X) (mono : Monotone s) (H : ℕ) {e : ℝ} (ep : 0<e) :
    e^2*(∑ w : I → X,if ∃ t≤H,e≤|aggregate p (s t) w| then weight p w else 0)≤2*Fintype.card I := by
  classical
  let rev := fun j => (s (H-j))ᶜ
  have mon : Monotone rev := fun i j le => Finset.compl_subset_compl.mpr (mono (Nat.sub_le_sub_left le H))
  let event := fun (S : ℕ → Finset X) (w : I → X) => ∃ t≤H,mass p (S t)≤1/2 ∧ e≤|aggregate p (S t) w|
  have cover (w : I → X) (bad : ∃ t≤H,e≤|aggregate p (s t) w|) : event s w ∨ event rev w := by
    obtain ⟨t,ht,big⟩ := bad
    by_cases sm : mass p (s t)≤1/2
    · exact Or.inl ⟨t,ht,sm,big⟩
    · right; refine ⟨H-t,Nat.sub_le _ _,?_⟩
      have id : H-(H-t)=t := by omega
      dsimp [rev]; rw [id,aggregate_compl p one,abs_neg]
      have h := sum_add_sum_compl (s t) p
      rw [one] at h; change mass p (s t)+mass p (s t)ᶜ=1 at h
      exact ⟨by linarith,big⟩
  have joint (w : I → X) : (if ∃ t≤H,e≤|aggregate p (s t) w| then weight p w else 0)≤
      (if event s w then weight p w else 0)+(if event rev w then weight p w else 0) := by
    have hp : 0≤weight p w := prod_nonneg (fun _ _ => non _)
    by_cases hit : ∃ t≤H,e≤|aggregate p (s t) w|
    · rw [if_pos hit]
      rcases cover w hit with a|b
      · rw [if_pos a]; split_ifs <;> linarith
      · rw [if_pos b]; split_ifs <;> linarith
    · rw [if_neg hit]; split_ifs <;> linarith
  have bound := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun w _ => joint w)) (sq_nonneg e)
  rw [sum_add_distrib,mul_add] at bound
  exact bound.trans ((add_le_add (half_rank_maximum p non one s mono H ep) (half_rank_maximum p non one rev mon H ep)).trans_eq (by ring))

end GTAll.HitTimes
