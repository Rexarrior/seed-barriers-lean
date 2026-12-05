import GTAll.RankOutputs

set_option autoImplicit false

namespace GTAll.Endpoints

open Finset MeasureTheory GTAll.Marks GTAll.HitTimes

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

def totalHits (R : V → ℕ) (z : Tape V) (t : ℕ) : Finset V :=
  univ.filter (fun v => R v≤rowCount t (fun j : Fin t => z (j.val,v)))

omit [DecidableEq V] in
theorem total_hits_mono (R : V → ℕ) (z : Tape V) : Monotone (totalHits R z) := by
  intro t H ht v hv
  obtain ⟨_,q⟩ := mem_filter.mp hv
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  apply q.trans
  change rowCount t (fun j : Fin t => z (j.val,v))≤rowCount H (fun j : Fin H => z (j.val,v))
  calc
    _ = rowCount t (fun k : Fin H => z (k.val,v)) := row_count_prefix ht (fun k : Fin H => z (k.val,v))
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2.1).trans_le ht,(mem_filter.mp hi).2.2⟩

theorem active_total_card (S : Finset V) (R : V → ℕ) (z : Tape V) (t : ℕ) :
    (S ∪ totalHits R z t).card=S.card+lastingCount S R z t := by
  exact active_card S R (prefixTape t z) t

/-- Passage up to the terminal test rank yields both size bounds on the actual
    bootstrap closure by counting even the independently completed seed rows. -/
theorem passage_counts (hn : Fintype.card V≤n) (S : Finset V) (R : V → ℕ) (w : Innovations n V)
    (t : ℕ) (live : ∀ k≤t,k<S.card+lastingCount S R (fullTape S R w) k) :
    let T := (closure (graph w.1) R S).card
    let hit := totalHits R (fullTape S R w) t
    t<T ∧ Fintype.card V-T≤hitᶜ.card ∧ (hit.filter (fun v => R v=2)).card≤T := by
  let T := (closure (graph w.1) R S).card
  let z := fullTape S R w
  have stop := (full_extinction hn S R w).1
  change (S.card:ℤ)+(lastingCount S R z T:ℤ)-(T:ℤ)=0 at stop
  have id : S.card+lastingCount S R z T=T := by omega
  have passed : t<T := by
    by_contra! no
    have h := live T no
    change T<S.card+lastingCount S R z T at h
    omega
  have h : (totalHits R z t).card≤T := (card_le_card
    ((total_hits_mono R z passed.le).trans (subset_union_right (s₁:=S)))).trans_eq
    ((active_total_card S R z T).trans id)
  exact ⟨passed,by rw [card_compl]; exact Nat.sub_le_sub_left h _,(card_filter_le _ _).trans h⟩

/-- Each individual latent hit before the terminal rank lies in the actual
    graph closure, even when the hit belongs to an independently completed seed row. -/
theorem hit_vertices_in_closure (hn : Fintype.card V≤n) (S : Finset V) (R : V → ℕ)
    (w : Innovations n V) (t : ℕ) (passed : t≤(closure (graph w.1) R S).card) :
    totalHits R (fullTape S R w) t⊆closure (graph w.1) R S := by
  let T := (closure (graph w.1) R S).card
  let x := latent S R w.1
  have trace := graph_extinction_labels hn S R w.1
  have sub := total_hits_mono R (fullTape S R w) passed
  intro v hv
  rw [←trace.2.2.2]
  apply mem_union_right
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h := (mem_filter.mp (sub hv)).2
  change R v≤rowCount T (fun j : Fin T => fullTape S R w (j.val,v)) at h
  have eq : (fun j : Fin T => fullTape S R w (j.val,v))=
      (fun j : Fin T => x (Fin.castLE trace.1 j,v)) := by
    funext j; simp [fullTape,splice,j.isLt.trans_le trace.1,x,Fin.castLE]
  rw [eq] at h
  exact h.trans_eq (row_count_prefix trace.1 (fun j : Fin n => x (j,v)))

end GTAll.Endpoints
