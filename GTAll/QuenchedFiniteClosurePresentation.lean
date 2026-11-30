import GTAll.Closure
namespace GTAll
/-- A common presentation for closure under the two decision procedures
for equality on finite vertex labels used by the graph and cutoff laws. -/
noncomputable def canonicalFinClosure {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → ℕ)
    (s : Finset (Fin n)) : Finset (Fin n) :=
  @closure (Fin n) (Fin.fintype n) (instDecidableEqFin n) G (fun _ _ => Classical.propDecidable _) r s

theorem fin_closure_canonical {n : ℕ} (f : Fintype (Fin n)) (d : DecidableEq (Fin n)) (G : SimpleGraph (Fin n))
    (a : DecidableRel G.Adj) (r : Fin n → ℕ) (s : Finset (Fin n)) :
    @closure (Fin n) f d G a r s=canonicalFinClosure G r s := by
  cases Subsingleton.elim f (Fin.fintype n)
  cases Subsingleton.elim d (instDecidableEqFin n)
  cases Subsingleton.elim a (fun _ _ => Classical.propDecidable _ : DecidableRel G.Adj)
  rfl
end GTAll
