import GTAll.HitProduct

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] [DecidableEq Ω] in
/-- Weighted quadratic Jensen on a history atom, with no division by its mass. -/
theorem atom_second_moment (atom : Finset Ω) (p U : Ω → ℝ) (pos : ∀ w,0≤p w) (c : ℝ)
    (mean : (∑ w∈atom,p w*U w)=c*∑ w∈atom,p w) :
    c^2*(∑ w∈atom,p w)≤∑ w∈atom,p w*(U w)^2 := by
  have non : 0≤∑ w∈atom,p w*(U w-c)^2 := sum_nonneg (fun w _ => mul_nonneg (pos w) (sq_nonneg _))
  have expand (w) : p w*(U w-c)^2=p w*(U w)^2-(2*c)*(p w*U w)+c^2*p w := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,mean] at non
  linarith

/-- A finite collection of disjoint stopped cells. The conditional first moment
    determines their centers, and one terminal second moment pays all crossings. -/
theorem maximal_cells {A : Type*} [DecidableEq A] (p U : Ω → ℝ) (pos : ∀ w,0≤p w)
    (cells : Finset A) (fiber : A → Finset Ω) (dis : (cells : Set A).PairwiseDisjoint fiber)
    (c : A → ℝ) {e : ℝ} (ep : 0≤e) (cross : ∀ a∈cells,e≤|c a|)
    (mean : ∀ a∈cells,(∑ w∈fiber a,p w*U w)=c a*∑ w∈fiber a,p w) :
    e^2*(∑ w∈cells.biUnion fiber,p w)≤∑ w,p w*(U w)^2 := by
  rw [sum_biUnion dis,mul_sum]
  apply (sum_le_sum (fun a ha => ?_)).trans
  · rw [←sum_biUnion dis]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => mul_nonneg (pos w) (sq_nonneg _))
  · have sq : e^2≤(c a)^2 := by simpa using (sq_le_sq₀ ep (abs_nonneg _)).mpr (cross a ha)
    exact (mul_le_mul_of_nonneg_right sq (sum_nonneg (fun w _ => pos w))).trans
      (atom_second_moment (fiber a) p U pos (c a) (mean a ha))

section First
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
def observe (s : Finset X) (x : X) : Option X := if x∈s then some x else none
def hitCell (s : Finset X) (w : I → X) : I → Finset X := fun i => if w i∈s then {w i} else sᶜ

theorem same_cell (s : Finset X) (w y : I → X) :
    y∈Fintype.piFinset (hitCell s w) ↔ ∀ i,observe s (w i)=observe s (y i) := by
  simp only [Fintype.mem_piFinset]
  apply forall_congr'; intro i
  by_cases h : w i∈s <;> by_cases g : y i∈s <;> simp [hitCell,observe,h,g,eq_comm]
  · intro eq; exact g (eq ▸ h)

omit [Fintype X] in
theorem past_hit {s u : Finset X} (su : s⊆u) {x y : X} (heq : observe u x=observe u y) :
    (x∈s ↔ y∈s) := by
  by_cases hx : x∈u
  · by_cases hy : y∈u
    · simp only [observe,hx,hy,if_true,Option.some.injEq] at heq; rw [heq]
    · simp [observe,hx,hy] at heq
  · by_cases hy : y∈u
    · simp [observe,hx,hy] at heq
    · exact iff_of_false (fun h => hx (su h)) (fun h => hy (su h))

def firstExcess (b : ℕ → Prop) [DecidablePred b] (H : ℕ) := let times := insert (H+1) ((range (H+1)).filter b)
  times.min' (insert_nonempty _ _)

end First
end GTAll.HitTimes
