import GTAll.ClockTrace

namespace GTAll.ClockQueue

open Finset GTAll.Pairing

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

/-- Reserve an active end when possible. After the halt the same reserved-end policy
    continues pairing the residual set for the uniform completion. -/
noncomputable def reserveEnd [Nonempty E] (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (b s : Finset E) : E := by
  classical
  exact if x : ∃ e∈s,owner e∈active owner R seed b then x.choose
    else if y : s.Nonempty then y.choose else Classical.choice ‹Nonempty E›

omit [Fintype E] [DecidableEq E] in
theorem reserve_valid [Nonempty E] (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (b s : Finset E) (hs : s.Nonempty) : reserveEnd owner R seed b s∈s := by
  classical
  unfold reserveEnd; split_ifs with h
  · exact h.choose_spec.1
  · exact hs.choose_spec

omit [Fintype E] [DecidableEq E] in
theorem reserve_active [Nonempty E] (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (b s : Finset E) (hs : ∃ e∈s,owner e∈active owner R seed b) :
    owner (reserveEnd owner R seed b s) ∈ active owner R seed b := by
  classical
  simp only [reserveEnd,dif_pos hs]
  exact hs.choose_spec.2

def addMark (owner : E → V) (R : V → ℕ) (seed : Finset V) (b : Finset E) (r w : E) :=
  if owner r∈active owner R seed b then insert w b else b

noncomputable def activePrefix [Nonempty E] (owner : E → V) (R : V → ℕ) (seed : Finset V) :
    ℕ → Finset E → List E → List (E × E)
  | 0,_,_ => []
  | k+1,b,l => by
    classical
    let r := reserveEnd owner R seed b l.toFinset
    exact if owner r∈active owner R seed b then
      match l.erase r with
      | [] => []
      | w::q => (r,w)::activePrefix owner R seed k (insert w b) q
    else []

/-- The stopped sequence records each reservation and its earliest available partner. -/
inductive Journey (owner : E → V) (R : V → ℕ) (seed : Finset V) (time : E → ℝ) :
    ℝ → Finset E → Finset E → ℝ → Finset E → Finset E → List (E × E) → Prop
  | stop {u s b} : (∀ e∈s,owner e∉active owner R seed b) → Journey owner R seed time u s b u s b []
  | ring {u s b r w τ t c p} : r∈s → owner r∈active owner R seed b → w∈s.erase r →
      (∀ e∈s.erase r,time w≤time e) →
      Journey owner R seed time (time w) ((s.erase r).erase w) (insert w b) τ t c p →
      Journey owner R seed time u s b τ t c ((r,w)::p)

omit [Fintype E] in
/-- A stopped execution exists with exactly the same prefix as the complete
    measurable clock-based matching, including the case with no active end. -/
theorem schedule_prefix [Nonempty E] (owner : E → V) (R : V → ℕ) (seed : Finset V)
    (time : E → ℝ) (k : ℕ) (l : List E) (nd : l.Nodup) (even : l.length=2*k)
    (sorted : l.Pairwise (fun x y => time x≤time y)) (u : ℝ) (b : Finset E) :
    ∃ τ t c p, Journey owner R seed time u l.toFinset b τ t c p ∧
      p.IsPrefix (schedule (reserveEnd owner R seed) (addMark owner R seed) k b l) ∧
      p=activePrefix owner R seed k b l := by
  classical
  induction k generalizing l u b with
  | zero =>
    have eq : l=[] := List.length_eq_zero_iff.mp (by simpa using even)
    subst l
    exact ⟨u,∅,b,[],by simpa using (Journey.stop (owner:=owner) (R:=R) (seed:=seed) (time:=time) (u:=u) (s:=∅) (b:=b) (by simp)),List.nil_prefix,rfl⟩
  | succ k ih =>
    by_cases avail : ∃ e∈l.toFinset,owner e∈active owner R seed b
    · let r := reserveEnd owner R seed b l.toFinset
      have hr : r∈l.toFinset := reserve_valid owner R seed b _ ⟨avail.choose,avail.choose_spec.1⟩
      have ha : owner r∈active owner R seed b := reserve_active owner R seed b _ avail
      have erased := erase_order (S:=l.toFinset) (mem_orders.mpr ⟨nd,rfl⟩) r
      have len := List.length_erase_of_mem (List.mem_toFinset.mp hr)
      cases eq : l.erase r with
      | nil => rw [eq] at len; simp at len; omega
      | cons w q =>
        rw [eq] at erased len
        have hw : w∈l.toFinset.erase r := by rw [←(mem_orders.mp erased).2]; simp
        have qord := (cons_order hw).mp erased
        obtain ⟨nq,sq⟩ := mem_orders.mp qord
        have so := sorted.erase r
        rw [eq,List.pairwise_cons] at so
        have first (e : E) (he : e∈l.toFinset.erase r) : time w≤time e := by
          rw [←(mem_orders.mp erased).2,List.mem_toFinset,List.mem_cons] at he
          exact he.elim (fun h => h ▸ le_rfl) (so.1 _)
        obtain ⟨τ,t,c,p,path,pref,exactPrefix⟩ := ih q nq (by simp only [List.length_cons] at len; omega) so.2 (time w) (insert w b)
        refine ⟨τ,t,c,(r,w)::p,Journey.ring hr ha hw first (sq ▸ path),?_,?_⟩
        · change List.IsPrefix _ (match l.erase r with | [] => [] | w::q => (r,w)::schedule _ _ k (addMark owner R seed b r w) q)
          rw [eq,List.cons_prefix_cons]
          simpa [addMark,ha] using pref
        · change (r,w)::p=(if owner r∈active owner R seed b then _ else [])
          rw [if_pos ha]
          change _=(match l.erase r with | [] => [] | w::q => (r,w)::activePrefix owner R seed k (insert w b) q)
          rw [eq,exactPrefix]
    · have no (e : E) (he : e∈l.toFinset) : owner e∉active owner R seed b := fun h => avail ⟨e,he,h⟩
      have non : l.toFinset.Nonempty := by
        have nz : l≠[] := by rintro rfl; simp at even
        simpa using nz
      exact ⟨u,l.toFinset,b,[],Journey.stop no,List.nil_prefix,by
        simp [activePrefix,no _ (reserve_valid owner R seed b _ non)]⟩

end GTAll.ClockQueue
