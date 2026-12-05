import GTAll.ConditionedHistories

namespace GTAll.Enumeration
open Finset
set_option autoImplicit false
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Chronological orders at different deterministic caps agree up to the
    smaller cap even for history-dependent reservation of the first end. -/
theorem reveal_length (choose : ReserveRule E) (f : Perfect E) (t : ℕ) (h : List (E × E)) (R : Finset E) :
    (reveal choose f t h R).length=t+h.length := by
  induction t generalizing h R with
  | zero => simp [reveal]
  | succ t ih => simp [reveal,ih]; omega

theorem reveal_extends (choose : ReserveRule E) (f : Perfect E) {t m : ℕ} (cap : m≤t) (h : List (E × E)) (R : Finset E) :
    (reveal choose f m h R).reverse <+: (reveal choose f t h R).reverse := by
  have full (a : ℕ) (h' : List (E × E)) (S : Finset E) : h'.reverse <+: (reveal choose f a h' S).reverse := by
    induction a generalizing h' S with
    | zero => exact List.prefix_refl _
    | succ a ih =>
      let x := choose h' S
      let v := (x,f.val x)
      exact (show h'.reverse <+: (v::h').reverse by rw [List.reverse_cons]; exact List.prefix_append _ _).trans
        (ih (v::h') ((S.erase x).erase (f.val x)))
  induction m generalizing t h R with
  | zero => exact full t h R
  | succ m ih =>
    cases t with
    | zero => omega
    | succ t => exact ih (by omega) _ _

theorem capped_observable (choose : ReserveRule E) (f : Perfect E) {t m : ℕ} (cap : m≤t)
    (r : ℕ) (limit : r≤m) (R : Finset E) :
    ((reveal choose f t [] R).reverse).take r=((reveal choose f m [] R).reverse).take r := by
  obtain ⟨tail,eq⟩ := reveal_extends choose f cap [] R
  rw [←eq]
  apply List.take_append_of_le_length
  simpa only [List.length_reverse,reveal_length,List.length_nil,Nat.add_zero] using limit

end GTAll.Enumeration
