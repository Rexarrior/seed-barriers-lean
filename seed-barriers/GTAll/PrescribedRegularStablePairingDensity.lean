import GTAll.PrescribedRegularInternalWitness
import GTAll.Closure
namespace GTAll.Prescribed
open Finset GTAll.Pairing GTAll.Enumeration GTAll.Clocks

/-- A nonempty physical residual in a simple regular configuration
contains more than d-cap incident internal stubs per inactive vertex.
All cells here are the original undirected matching, and distinct ports
at a vertex have distinct neighbours by simplicity. -/
theorem regular_stable_matching_density (n d cap : ℕ) (f : Perfect (Fin n × Fin d))
    (simplicity : SimpleEnds Prod.fst f.val) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (realized : ∀ x : Fin n × Fin d,G.Adj x.1 (f.val x).1)
    (R : Fin n → ℕ) (bounded : ∀ i,R i≤cap) (S : Finset (Fin n)) :
    let A := GTAll.closure G R S
    let X := Aᶜ
    let U := X ×ˢ (univ : Finset (Fin d))
    X.Nonempty →
      d+1-cap≤X.card ∧ X.card*(d+1-cap)≤(U.filter (fun w => (f.val w).1∈X)).card := by
  classical
  intro A X U nonempty
  let inside (x : Fin n) := (univ : Finset (Fin d)).filter fun p => (f.val (x,p)).1∈X
  have inject (x : Fin n) : Function.Injective (fun p : Fin d => (f.val (x,p)).1) := by
    intro p q same
    exact congrArg Prod.snd (simplicity.noParallel (e:=(x,p)) (e':=(x,q)) rfl same)
  have price (x : Fin n) (hx : x∈X) : d+1-cap≤(inside x).card := by
    have early : (G.neighborFinset x ∩ A).card < R x := by
      by_contra! enough
      apply mem_compl.mp hx
      change x∈GTAll.closure G R S
      rw [←GTAll.closure_fixed G R S]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,enough⟩)
    let out := (univ : Finset (Fin d)).filter fun p => (f.val (x,p)).1∉X
    have ext : out.card≤(G.neighborFinset x ∩ A).card := by
      apply card_le_card_of_injOn (fun p => (f.val (x,p)).1)
      · intro p hp
        exact mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr (realized (x,p)),
          by simpa only [X,mem_compl,not_not] using (mem_filter.mp hp).2⟩
      · exact (inject x).injOn
    have sum : (inside x).card+out.card=d := by
      simpa only [card_univ,Fintype.card_fin] using
        (filter_card_add_filter_neg_card_eq_card (s:=univ) (fun p : Fin d => (f.val (x,p)).1∈X))
    have caprow := early.trans_le (bounded x)
    omega
  have sum : (U.filter (fun w => (f.val w).1∈X)).card=∑ x∈X,(inside x).card := by
    simp only [U,inside,card_filter,sum_product]
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := nonempty
    apply (price x hx).trans
    exact card_le_card_of_injOn (fun p => (f.val (x,p)).1) (fun _ hp => (mem_filter.mp hp).2) (inject x).injOn
  · rw [sum]
    exact (show X.card*(d+1-cap)=∑ _x∈X,(d+1-cap) by simp).trans_le (sum_le_sum price)
end GTAll.Prescribed
