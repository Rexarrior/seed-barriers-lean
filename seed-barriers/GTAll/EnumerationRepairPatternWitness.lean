import GTAll.EnumerationPartnerOwnerCollision
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [DecidableEq E]

/-- Concrete witness for a preexisting third edge parallel to the repair:
its position in the port-pair product, the three unordered constraints, and
their simultaneous occurrence on the original matching. -/
theorem original_parallel_pattern_witness (owner : E → V) {x y : E} (xy : x≠y) (f : Perfect E)
    (notPair : f.val x≠y) {u v : E} (edges : f.val u=v) (ou : owner u=owner (f.val x)) (ov : owner v=owner (f.val y))
    (nA : s(u,v)≠s(x,f.val x)) (nB : s(u,v)≠s(y,f.val y)) :
    let pool := portPairs owner ×ˢ portPairs owner
    let W (j : (E × E) × (E × E)) : Finset (E × E) := {(x,j.1.1),(y,j.2.1),(j.1.2,j.2.2)}
    let j := ((f.val x,u),(f.val y,v))
    j∈pool ∧ nonoverlappingPairs (W j) ∧ (W j).card=3 ∧ f∈pairingCylinder (W j) := by
  intro pool W j
  have ab : s(x,f.val x)≠s(y,f.val y) := fun eq => (Sym2.eq_iff.mp eq).elim (fun h => xy h.1) (fun h => notPair h.2)
  have lift (a b : E × E) (ne : s(a.1,a.2)≠s(b.1,b.2)) : a≠b := fun eq => ne (congrArg (fun p : E × E => s(p.1,p.2)) eq)
  have uA := lift (u,v) (x,f.val x) nA
  have uB := lift (u,v) (y,f.val y) nB
  have AB := lift (x,f.val x) (y,f.val y) ab
  have matched : f∈pairingCylinder (W j) := by
    intro z hz
    simp only [W,j,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> first | rfl | exact edges
  refine ⟨mem_product.mpr ⟨(pair_iff owner _ _).mpr ou.symm,(pair_iff owner _ _).mpr ov.symm⟩,
    nonoverlap_of_actual_unoriented_pairs _ f matched ?_,by simp [W,j,AB,uA.symm,uB.symm],matched⟩
  intro a ha b hb ne
  simp only [W,j,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (ne rfl).elim | exact ab | exact ab.symm | exact nA | exact nA.symm | exact nB | exact nB.symm

end GTAll.Enumeration
