import GTAll.AdaptivePairing

namespace GTAll.Pairing

open Finset

/-- Under a uniform ordering, adaptive reservation produces the same number
    of priority orders for each perfect matching. The numerator is (2k)‼. -/
theorem uniform_completion {E σ : Type*} [DecidableEq E]
    (reserve : σ → Finset E → E) (update : σ → E → E → σ)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ) (h : σ)
    (S : Finset E) (f : E → E) (even : S.card=2*k) (mate : Mate S f) :
    (compatible reserve update k h S f).card=Nat.doubleFactorial (2*k) := by
  classical
  induction k generalizing h S with
  | zero =>
    have eq : S=∅ := Finset.card_eq_zero.mp (by simpa using even)
    subst S
    simp [compatible,schedule,orders,Nat.doubleFactorial]
  | succ k ih =>
    let r := reserve h S
    let w := f r
    let R := (S.erase r).erase w
    let next := update h r w
    let tail := compatible reserve update k next R f
    let ok := tail.image (List.cons w)
    have hr : r∈S := valid _ _ (card_pos.mp (by omega))
    have hw : w∈S.erase r := mem_erase.mpr ⟨mate.moves _ hr,mate.stays _ hr⟩
    have cardR : R.card=2*k := by dsimp [R]; rw [card_erase_of_mem hw,card_erase_of_mem hr]; omega
    have tailN : tail.card=Nat.doubleFactorial (2*k) := ih next R cardR (mate_remove mate hr)
    have okN : ok.card=tail.card := card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)
    have sub {l : List E} (hl : l∈ok) : l∈orders (S.erase r) := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
      apply (cons_order hw).mpr
      exact (mem_filter.mp ht).1
    have eq : compatible reserve update (k+1) h S f=(orders S).filter (fun l => l.erase r∈ok) := by
      ext l; simp only [compatible,mem_filter,and_congr_right_iff]
      intro hl
      have set := (mem_orders.mp hl).2
      have er := erase_order hl r
      have nz : l.erase r≠[] := by
        have u := (mem_orders.mp er).2
        rintro none; rw [none,List.toFinset_nil] at u
        have z := congrArg Finset.card u
        rw [card_empty,card_erase_of_mem hr,even] at z; omega
      cases e : l.erase r with
      | nil => exact (nz e).elim
      | cons v s =>
        have sst : v::s∈orders (S.erase r) := e ▸ er
        have sum : schedule reserve update (k+1) h l=(r,v)::schedule reserve update k (update h r v) s := by
          simp only [schedule,set]; change (match l.erase r with | [] => [] | x::t => (r,x)::schedule reserve update k (update h r x) t)=_
          rw [e]
        rw [sum]
        constructor
        · intro le
          have val : w=v := le (r,v) (by simp)
          subst v
          have yes : s∈tail := mem_filter.mpr ⟨(cons_order hw).mp sst,fun u hu => le u (List.mem_cons_of_mem _ hu)⟩
          exact mem_image.mpr ⟨s,yes,rfl⟩
        · intro found
          obtain ⟨t,ht,eq⟩ := mem_image.mp found
          obtain ⟨same,sameTail⟩ := List.cons.inj eq
          subst v; subst s
          intro u hu
          rcases List.mem_cons.mp hu with rfl|hu
          · rfl
          · exact (mem_filter.mp ht).2 _ hu
    rw [eq,←sum_card_fiberwise_eq_card_filter]
    have count : (∑ l∈ok,((orders S).filter (fun u => u.erase r=l)).card)=ok.card*S.card :=
      sum_const_nat (fun l hl => erase_fibre_card S hr (sub hl))
    rw [count,okN,tailN,even,show 2*(k+1)=2*k+2 by omega,Nat.doubleFactorial_add_two,Nat.mul_comm]

end GTAll.Pairing
