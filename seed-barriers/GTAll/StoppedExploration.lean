import GTAll.JourneyBounds
import GTAll.SimpleAssignment

namespace GTAll.ClockQueue

open Finset GTAll.Pairing GTAll.Clocks MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At almost every realization of the original clocks, the greedy exploration
    is a prefix of its uniform completed pairing. The displayed signed clock
    queue holds at every physical time below the halt and at the halt itself. -/
theorem stopped_exploration {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (seed : Finset V)
    (k : ℕ) (even : n=2*k) :
    ∀ᵐ time ∂Measure.pi (fun _ : Fin n => lifetime),
      let full := schedule (reserveEnd owner R seed) (addMark owner R seed) k ∅ (priorityList (Tuple.sort time))
      ∃ τ s b p,Journey owner R seed time 0 univ ∅ τ s b p ∧ p.IsPrefix full ∧
        p=activePrefix owner R seed k ∅ (priorityList (Tuple.sort time)) ∧
        ringsBy time p 0=0 ∧
        (∀ v,0≤v → v<τ → 0≤(n:ℤ)-1-2*(ringsBy time p v:ℤ)-(inactive owner R seed (expiredSet time v):ℤ)) ∧
        (n:ℤ)-1-2*(ringsBy time p τ:ℤ)-(inactive owner R seed (expiredSet time τ):ℤ)= -1 ∧
        ∀ (f : Fin n → Fin n) (mate : Mate univ f) (simple : SimpleEnds owner f)
          [DecidableRel (matchGraph owner f mate simple).Adj],(∀ e∈full,f e.1=e.2) →
          active owner R seed b=GTAll.closure (matchGraph owner f mate simple) R seed := by
  filter_upwards [clocks_positive n,clocks_injective n] with time pos inj
  dsimp only
  let L := priorityList (Tuple.sort time)
  have lp : L∈orders univ := by rw [←list_orders]; exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨nd,base⟩ := mem_orders.mp lp
  have len : L.length=2*k := by rw [←List.toFinset_card_of_nodup nd,base,card_univ,Fintype.card_fin,even]
  have sorted : L.Pairwise (fun x y => time x≤time y) := List.pairwise_ofFn.mpr (fun _ _ hij => Tuple.monotone_sort time hij.le)
  obtain ⟨τ,s,b,p,path,pref,exactPrefix⟩ := schedule_prefix owner R seed time k L nd len sorted 0 ∅
  rw [base] at path
  have tr : ClockTrace owner R seed time 0 univ ∅ := .start
  obtain ⟨_,stamps,_,stop⟩ := journey_times owner R seed time pos inj path tr
  obtain ⟨wait,final⟩ := journey_queue owner R seed time pos inj path tr
  simp only [card_univ,Fintype.card_fin] at wait final
  have start : ringsBy time p 0=0 := by
    change (p.filter _).length=0
    have eq : (p.filter (fun e => decide (time e.2≤0)))=[] := by
      apply List.filter_eq_nil_iff.mpr
      exact fun e he => by simp [not_le_of_gt (stamps e he).1]
    rw [eq,List.length_nil]
  refine ⟨τ,s,b,p,path,pref,exactPrefix,start,wait,final,?_⟩
  intro f mate simple _ full
  have reach := journey_reach owner R seed time f path Reach.start (fun e he => full _ (pref.subset he))
  exact terminal_closure owner R seed f mate simple reach stop

end GTAll.ClockQueue
