import GTAll.EnumerationInput
namespace GTAll.Enumeration
open Finset GTAll.GraphPorts
open scoped Classical

/-- Realize every even degree vector as labelled stubs. No prior graph or
graphicality hypothesis is used, and degree-zero vertices are retained. -/
theorem any_even_list_has_labelled_ports {n m : ℕ} (r : Fin n → ℕ) (total : ∑ i,r i=2*m) :
    ∃ owner : Fin (2*m) → Fin n, ∀ i,Fintype.card (Port owner i)=r i := by
  classical
  have card : Fintype.card ((i : Fin n) × Fin (r i))=2*m := by simpa using total
  let e := (Fintype.equivFinOfCardEq card).symm
  let owner (x : Fin (2*m)) := (e x).1
  refine ⟨owner,fun i => ?_⟩
  let lift (j : Fin (r i)) : Port owner i := ⟨e.symm ⟨i,j⟩,by simp [owner]⟩
  have inj : Function.Injective lift := by
    intro a b h
    have eq := e.symm.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj eq).2
  have onto : Function.Surjective lift := by
    rintro ⟨x,h⟩
    change (e x).1=i at h
    have fiber (z : (v : Fin n) × Fin (r v)) (hz : z.1=i) : ∃ j : Fin (r i),Sigma.mk i j=z := by
      rcases z with ⟨v,j⟩
      change v=i at hz
      subst v
      exact ⟨j,rfl⟩
    obtain ⟨j,hj⟩ := fiber (e x) h
    exact ⟨j,Subtype.ext (e.symm_apply_eq.mpr hj)⟩
  exact (Fintype.card_congr (Equiv.ofBijective lift ⟨inj,onto⟩).symm).trans (Fintype.card_fin _)
end GTAll.Enumeration
