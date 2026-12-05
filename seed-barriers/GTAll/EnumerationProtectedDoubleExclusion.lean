import GTAll.EnumerationParallelSiteIdentity
namespace GTAll.Enumeration
open Finset GTAll.Pairing
open scoped Classical
variable {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]

/-- A history which excludes the target index cannot simultaneously forbid
both of its physical edges under some alternative canonical indexing. -/
theorem two_locked_edges_absent_from_earlier_witness (owner : E → V) {x u y v : E}
    (original : .inr ((x,u),(y,v))∈canonicalWitnesses owner) (T : Finset (DefectIndex E))
    (canonical : T⊆canonicalWitnesses owner) (outside : .inr ((x,u),(y,v))∉T)
    (j : DefectIndex E) (prev : j∈T) :
    ¬((∃ z∈constraints j,s(z.1,z.2)=s(x,y)) ∧ ∃ z∈constraints j,s(z.1,z.2)=s(u,v)) := by
  have data := (mem_filter.mp original).2
  obtain ⟨_,_,sx,sy,_⟩ := data.1
  obtain ⟨left,early⟩ := data.2
  have right : owner u<owner v := sx ▸ sy ▸ left
  have different : s(x,y)≠s(u,v) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨xu,_⟩ | ⟨xv,_⟩
    · exact early.ne xu
    · exact left.ne ((congrArg owner xv).trans sy.symm)
  rintro ⟨⟨a,ha,ea⟩,b,hb,eb⟩
  have ab : a≠b := fun eq => different (ea.symm.trans ((congrArg (fun z : E × E => s(z.1,z.2)) eq).trans eb))
  rcases j with ⟨i,k⟩ | ⟨⟨i,k⟩,⟨p,q⟩⟩
  · have ha' : a=(i,k) := mem_singleton.mp ha
    have hb' : b=(i,k) := mem_singleton.mp hb
    exact ab (ha'.trans hb'.symm)
  · have c := (mem_filter.mp (canonical prev)).2
    obtain ⟨_,_,oi,op,_⟩ := c.1
    obtain ⟨ip,ik⟩ := c.2
    have kq : owner k<owner q := oi ▸ op ▸ ip
    apply outside
    have eq : ((i,k),(p,q))=((x,u),(y,v)) := by
      apply canonical_double_from_its_two_edges owner ip kq left right ik early
      change a∈({(i,p),(k,q)} : Finset (E × E)) at ha
      change b∈({(i,p),(k,q)} : Finset (E × E)) at hb
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (ab rfl).elim
      · exact Or.inl ⟨ea,eb⟩
      · exact Or.inr ⟨eb,ea⟩
      · exact (ab rfl).elim
    exact eq ▸ prev
end GTAll.Enumeration
