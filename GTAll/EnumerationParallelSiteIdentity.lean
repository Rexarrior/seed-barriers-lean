import GTAll.EnumerationCanonicalObstructions
namespace GTAll.Enumeration
open Finset GTAll.Pairing
variable {E V : Type*} [LinearOrder E] [LinearOrder V]

omit [LinearOrder E] in
private theorem forward_ports_eq (owner : E → V) {a b x y : E} (ab : owner a<owner b)
    (xy : owner x<owner y) (same : s(a,b)=s(x,y)) : a=x ∧ b=y := by
  rcases Sym2.eq_iff.mp same with same | ⟨ay,bx⟩
  · exact same
  · rw [ay,bx] at ab
    exact (lt_asymm ab xy).elim

/-- Two canonical parallel-pair witnesses on the same two physical edges
are identical. This singles out the intended double when the second prescribed
edge is forced while the first is locked. -/
theorem canonical_double_from_its_two_edges (owner : E → V) {a b u v x y p q : E}
    (cab : owner a<owner b) (cuv : owner u<owner v) (cxy : owner x<owner y) (cpq : owner p<owner q)
    (first : a<u) (second : x<p)
    (same : (s(a,b)=s(x,y) ∧ s(u,v)=s(p,q)) ∨ (s(a,b)=s(p,q) ∧ s(u,v)=s(x,y))) :
    ((a,u),(b,v))=((x,p),(y,q)) := by
  rcases same with ⟨l,r⟩ | ⟨l,r⟩
  · obtain ⟨rfl,rfl⟩ := forward_ports_eq owner cab cxy l
    obtain ⟨rfl,rfl⟩ := forward_ports_eq owner cuv cpq r
    rfl
  · obtain ⟨rfl,rfl⟩ := forward_ports_eq owner cab cpq l
    obtain ⟨rfl,rfl⟩ := forward_ports_eq owner cuv cxy r
    exact (lt_asymm first second).elim
end GTAll.Enumeration
