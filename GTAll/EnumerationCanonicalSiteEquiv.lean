import GTAll.EnumerationCanonicalObstructions
import GTAll.EnumerationForwardPairMass
namespace GTAll.Enumeration
open Finset GTAll.GraphPorts
open scoped Classical
variable {E V : Type*} [Fintype E] [LinearOrder E] [LinearOrder V]

abbrev PairingLoopSites (owner : E → V) := (v : V) × AscendingPair (Port owner v)
abbrev PairingDoubleSites (owner : E → V) := (z : AscendingPair V) ×
  (AscendingPair (Port owner z.1) × OrderedDistinct (Port owner z.2.val))

def siteIndex (owner : E → V) : PairingLoopSites owner ⊕ PairingDoubleSites owner → DefectIndex E
  | .inl ⟨_,x,y⟩ => .inl (x.val,y.val.val)
  | .inr ⟨_,p,q⟩ => .inr ((p.1.val,p.2.val.val),(q.1.val,q.2.val.val))

private theorem site_canonical (owner : E → V) (s : PairingLoopSites owner ⊕ PairingDoubleSites owner) :
    siteIndex owner s∈canonicalWitnesses owner := by
  rcases s with ⟨v,x,y,lt⟩ | ⟨⟨v,w,vw⟩,⟨x,u,xu⟩,⟨y,t,ty⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _,⟨(show x.val<y.val from lt).ne,x.property.trans y.property.symm⟩,lt⟩
  · have diff : owner x.val<owner y.val := by rw [x.property,y.property]; exact vw
    have dist : y.val≠t.val := fun eq => ty (Subtype.ext eq.symm)
    exact mem_filter.mpr ⟨mem_univ _,⟨(show x.val<u.val from xu).ne,dist,
      x.property.trans u.property.symm,y.property.trans t.property.symm,diff.ne⟩,diff,xu⟩

private def readSite (owner : E → V) (i : DefectIndex E) (h : i∈canonicalWitnesses owner) :
    PairingLoopSites owner ⊕ PairingDoubleSites owner := by
  rcases i with ⟨x,y⟩ | ⟨⟨x,u⟩,⟨y,t⟩⟩
  · have good := (mem_filter.mp h).2
    exact .inl ⟨owner x,⟨x,rfl⟩,⟨y,good.1.2.symm⟩,good.2⟩
  · have good := (mem_filter.mp h).2
    exact .inr ⟨⟨owner x,owner y,good.2.1⟩,⟨⟨x,rfl⟩,⟨u,good.1.2.2.1.symm⟩,good.2.2⟩,
      ⟨⟨y,rfl⟩,⟨t,good.1.2.2.2.1.symm⟩,fun eq => good.1.2.1 (congrArg Subtype.val eq.symm)⟩⟩

/-- Each canonical event has one site parameter, including the matching
between the two stubs at each endpoint of a double edge. -/
def canonicalSiteEquiv (owner : E → V) : PairingLoopSites owner ⊕ PairingDoubleSites owner ≃
    ↥(canonicalWitnesses owner) where
  toFun s := ⟨siteIndex owner s,site_canonical owner s⟩
  invFun i := readSite owner i.val i.property
  left_inv := by
    rintro (⟨v,⟨x,hx⟩,⟨y,hy⟩,lt⟩ | ⟨⟨v,w,vw⟩,⟨⟨x,hx⟩,⟨u,hu⟩,xu⟩,⟨⟨y,hy⟩,⟨t,ht⟩,ty⟩⟩)
    · subst v; rfl
    · change owner x = v at hx
      change owner y = w at hy
      subst v; subst w; rfl
  right_inv := by
    rintro ⟨(⟨x,y⟩ | ⟨⟨x,u⟩,⟨y,v⟩⟩),h⟩ <;> rfl
end GTAll.Enumeration
