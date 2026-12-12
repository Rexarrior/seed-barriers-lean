import Hypercube.Extension
import Hypercube.MarkedPatch
import Mathlib.Data.Finset.Prod

/-! The 21-point patch and the exact marked seed budget. -/
namespace Hypercube.Extension

set_option maxRecDepth 8192

/-- Split the eleven-bit address into its three- and eight-coordinate parts. -/
def decode (n : Nat) : Z × Y := (Fin.ofNat 8 (n/256), Fin.ofNat 256 n)
def encode (p : Z × Y) : Nat := p.1.val * 256 + p.2.val

private theorem encode_decode (h : n < 2048) : encode (decode n) = n := by
  simp only [decode,encode, Fin.val_ofNat]
  omega

private theorem decode_encode (p : Z × Y) : decode (encode p) = p := by
  obtain ⟨⟨z,hz⟩,⟨y,hy⟩⟩ := p
  apply Prod.ext <;> apply Fin.ext <;> simp only [decode, encode, Fin.val_ofNat] <;> omega

private theorem decode_edge (hx : x < 2048) (hn : w ∈ Marked.neighbors 11 x) :
    Box gz gy (decode x) (decode w) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  have hib := List.mem_range.mp hi
  have hxw : x ^^^ 2^i < 2048 := Nat.xor_lt_two_pow (n := 11) hx
    (Nat.pow_lt_pow_right (by decide) hib)
  have divEq : (x ^^^ 2^i)/256 = x/256 ^^^ (2^i / 256) := Nat.xor_div_two_pow (n := 8)
  have modEq : (x ^^^ 2^i)%256 = x%256 ^^^ (2^i % 256) := Nat.xor_mod_two_pow (n := 8)
  have zd : (decode x).1.val = x/256 := by simp only [decode,Fin.val_ofNat]; omega
  have wd : (decode (x ^^^ 2^i)).1.val = (x ^^^ 2^i)/256 := by
    simp only [decode,Fin.val_ofNat]; omega
  by_cases h : i < 8
  · have hh : 2^i < 256 := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    right
    refine ⟨Fin.ext ?_,⟨⟨i,h⟩,?_⟩⟩
    · rw [zd,wd,divEq,Nat.div_eq_of_lt hh,Nat.xor_zero]
    · change (x ^^^ 2^i)%256 = x%256 ^^^ 2^i
      simpa only [Nat.mod_eq_of_lt hh] using modEq
  · have hi8 : 2^i = 2^(i-8)*256 := by
      conv_lhs => rw [show i = (i-8)+8 by omega, pow_add]
      rfl
    left
    refine ⟨⟨⟨i-8,by omega⟩,?_⟩, Fin.ext ?_⟩
    · rw [wd,zd,divEq,hi8]
      simp
    · change x%256 = (x ^^^ 2^i)%256
      rw [modEq,hi8]
      simp

def patchSites (v : Z × Y) : Prop := encode v ∈ Marked.patch

theorem concrete_patch : Fills 4 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars ∨ patchSites v) := by
  intro P hc hs v
  have claim {x} (ha : Marked.Active 11 Marked.patchSeed x) : P (decode x) := by
    induction ha with
    | start hx h =>
      apply hs
      simp only [Marked.patchSeed,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
      rcases h with (h|h)|h
      · exact Or.inl (Fin.ext (by simp only [decode,Fin.val_ofNat,Fin.val_zero]; omega))
      · right; left
        simpa [decode,stars,Marked.star,Fin.ext_iff] using h
      · exact Or.inr (Or.inr (by simpa [patchSites,encode_decode hx] using h))
    | spread hx s hd hk hn _ ih =>
      have bound {w} (hw : w ∈ s) : w < 2048 := Marked.neighbor_bound hx (hn _ hw)
      apply hc _ (s.map decode) (hd.map_on ?_) (by simpa using hk)
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
        exact ⟨decode_edge hx (hn i hi),ih i hi⟩
      · intro i hi j hj eq
        simpa [encode_decode (bound hi),encode_decode (bound hj)] using congrArg encode eq
  have hv : encode v < 2048 := by have := v.1.isLt; have := v.2.isLt; unfold encode; omega
  simpa [decode_encode] using claim (Marked.patch_active _ hv)

/-- Geometric percolation part of the marked extension in every even inner
dimension. The only percolation hypothesis is the old marked base. -/
theorem even_extension (m : Nat) (old : Z × Inner m → Prop)
    (base : Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ old v)) :
    Fills 4 (Box gy (Box gz flipRel))
      (fun v => v.2.1 = 0 ∨ paid ∅ (pairSeeds m) old patchSites v) := by
  apply extension (L := pairSeeds m) (o := ∅) _ (Or.inl rfl) origin_fills (pairSeeds_fills m) base concrete_patch
  intro s h
  rcases h with ⟨i,hi,he⟩|⟨i,hi,he⟩ <;> exact (Finset.erase_ssubset hi).ne he.symm


def pairFin (m : Nat) : Finset (Inner m) :=
  insert ∅ (Finset.univ.image pairSet)

theorem mem_pairFin {m : Nat} {s : Inner m} : s ∈ pairFin m ↔ pairSeeds m s := by
  simp [pairFin,pairSeeds,eq_comm]

theorem card_pairFin (m : Nat) : (pairFin m).card = m + 1 := by
  have inj : Function.Injective (pairSet (m := m)) := by
    intro i j h
    have mem : (i,false) ∈ pairSet j := h ▸ Finset.mem_insert_self _ _
    simpa [pairSet] using mem
  have ne : ∅ ∉ Finset.univ.image (pairSet (m := m)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i he
    have m' : (i,false) ∈ pairSet i := Finset.mem_insert_self _ _
    rw [he] at m'
    exact Finset.notMem_empty _ m'
  simp [pairFin,Finset.card_insert_of_notMem ne,Finset.card_image_of_injective _ inj]

def auxFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) : Finset (Z × X) :=
  insert (5,o) (({3,6} : Finset Z) ×ˢ L)

private theorem auxFin_card {X : Type*} [DecidableEq X] (o : X) (L : Finset X) :
    (auxFin o L).card = 2*L.card+1 := by
  have hd : (5,o) ∉ ({3,6} : Finset Z) ×ˢ L := by simp [show (5:Z) ≠ 3 by decide,show (5:Z) ≠ 6 by decide]
  simp [auxFin,Finset.card_insert_of_notMem hd,Finset.card_product,show (3:Z) ≠ 6 by decide]

private def oldEmb (X : Type*) : (Z × X) ↪ (Y × (Z × X)) :=
  ⟨fun v => (0,v),fun _ _ h => congrArg Prod.snd h⟩

private def patchEmb {X : Type*} (o : X) : (Z × Y) ↪ (Y × (Z × X)) :=
  ⟨fun v => (v.2,v.1,o),fun _ _ h => Prod.ext (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h)⟩

def patchFin : Finset (Z × Y) := (Marked.patch.map decode).toFinset

private theorem patchFacts : patchFin.card = 21 ∧ ∀ v ∈ patchFin, v.2 ∉ stars ∧
    v.1 ∉ ([0,1,2,4] : List Z) := by
  refine ⟨by decide,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have := Marked.patch_properties.2.2 i hi
  obtain ⟨hb,hn,hz⟩ := this
  have hhi : i/256 < 8 := by omega
  constructor
  · simpa [decode,stars,Marked.star,Fin.ext_iff] using hn
  · simp [decode, Fin.ext_iff,Nat.mod_eq_of_lt hhi] at *
    omega

def paidFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (old : Finset (Z × X)) :
    Finset (Y × (Z × X)) :=
  (old.map (oldEmb X) ∪ (leaves.toFinset ×ˢ auxFin o L)) ∪ patchFin.map (patchEmb o)

theorem paidFin_card {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (old : Finset (Z × X)) :
    (paidFin o L old).card = old.card + 6*(2*L.card+1)+21 := by
  have cross : Disjoint (old.map (oldEmb X)) (leaves.toFinset ×ˢ auxFin o L) := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact (by decide : (0:Y) ∉ leaves) (List.mem_toFinset.mp (Finset.mem_product.mp hm).1)
  have later : Disjoint (old.map (oldEmb X) ∪ leaves.toFinset ×ˢ auxFin o L)
      (patchFin.map (patchEmb o)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hm
    have h := (patchFacts.2 w hw).1
    apply h
    rcases Finset.mem_union.mp hv with hold|haux
    · obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hold
      have he : (0:Y) = w.2 := congrArg Prod.fst hj
      rw [← he]
      decide
    · have hleaf : w.2 ∈ leaves := List.mem_toFinset.mp (Finset.mem_product.mp haux).1
      exact (by decide : ∀ i ∈ leaves, i ∈ stars) _ hleaf
  rw [paidFin,Finset.card_union_of_disjoint later,Finset.card_union_of_disjoint cross]
  simp [Finset.card_product,auxFin_card,show leaves.toFinset.card = 6 by decide,patchFacts.1]

theorem marked_sites {X : Type*} {o : X} {L : X → Prop} {old : Z × X → Prop}
    {v : Y × (Z × X)} (hz : v.2.1 ∈ ([0,1,2,4] : List Z)) :
    paid o L old patchSites v ↔ v.1 = 0 ∧ old v.2 := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨_,ha⟩|⟨hp,_⟩)
  · exact h
  · rcases ha with ⟨h|h,_⟩|⟨h,_⟩ <;> rw [h] at hz <;> contradiction
  · have mem : (v.2.1,v.1) ∈ patchFin := by
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hp,decode_encode _⟩)
    exact False.elim ((patchFacts.2 _ mem).2 hz)


private theorem patch_member (z : Z) (y : Y) : (z,y) ∈ patchFin ↔ patchSites (z,y) := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hb := (Marked.patch_properties.2.2 n hn).1
    unfold patchSites
    rw [← he,encode_decode hb]
    exact hn
  · intro h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨encode (z,y),h,decode_encode _⟩)

private theorem mem_oldEmb {X : Type*} [DecidableEq X] (old : Finset (Z × X))
    (y : Y) (v : Z × X) : (y,v) ∈ old.map (oldEmb X) ↔ y = 0 ∧ v ∈ old := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (0,w) = (y,v) from he)
    exact ⟨rfl,hw⟩
  · rintro ⟨rfl,h⟩
    exact Finset.mem_map.mpr ⟨v,h,rfl⟩

private theorem mem_patchEmb {X : Type*} [DecidableEq X] (o x : X) (y : Y) (z : Z) :
    (y,z,x) ∈ patchFin.map (patchEmb o) ↔ patchSites (z,y) ∧ x = o := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hv,he⟩ := Finset.mem_map.mp h
    obtain ⟨rfl,e⟩ := Prod.mk.inj (show (b,a,o) = (y,z,x) from he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(patch_member _ _).mp hv,rfl⟩
  · rintro ⟨h,rfl⟩
    exact Finset.mem_map.mpr ⟨(z,y),(patch_member z y).mpr h,rfl⟩

private theorem mem_auxFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (z : Z) (x : X) :
    (z,x) ∈ auxFin o L ↔ Aux o (· ∈ L) (z,x) := by
  simp only [auxFin, Finset.mem_insert, Finset.mem_product, Finset.mem_singleton,
    Prod.mk.injEq,Aux]
  exact or_comm

theorem mem_paidFin {X : Type*} [DecidableEq X] (o : X) (L : Finset X) (old : Finset (Z × X))
    (v : Y × (Z × X)) : v ∈ paidFin o L old ↔ paid o (· ∈ L) (· ∈ old) patchSites v := by
  rcases v with ⟨y,z,x⟩
  simp only [paidFin, Finset.mem_union, mem_oldEmb, mem_patchEmb, Finset.mem_product,
    List.mem_toFinset, mem_auxFin, paid]
  exact or_assoc

/-- Product-coordinate extension for an arbitrary inner graph with the two
required starting sets. On the free layer and each singleton layer every paid
site is an old one with eight new zero coordinates. -/
theorem lift_marked {X : Type*} [DecidableEq X] (g : Rel X) (o : X) (L : Finset X)
    (old : Finset (Z × X)) (loopless : ∀ x, ¬g x x) (ho : o ∈ L)
    (one : Fills 1 g (· = o)) (two : Fills 2 g (· ∈ L))
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ v ∈ old)) :
    ∃ S : Finset (Y × (Z × X)),
      S.card = old.card + 6*(2*L.card+1)+21 ∧
      (∀ v, v.2.1 ∈ ([0,1,2,4] : List Z) → (v ∈ S ↔ v.1 = 0 ∧ v.2 ∈ old)) ∧
      Fills 4 (Box gy (Box gz g)) (fun v => v.2.1 = 0 ∨ v ∈ S) := by
  refine ⟨paidFin o L old,paidFin_card _ _ _,?_,?_⟩
  · intro v hz
    rw [mem_paidFin, marked_sites hz]
  · have extn := extension (L := (· ∈ L)) loopless ho one two base concrete_patch
    intro P hc hs
    apply extn P hc
    intro v hv
    exact hs v (hv.imp_right ((mem_paidFin _ _ _ _).mpr))

/-- The extension at every even inner dimension with its exact seed budget. -/
theorem marked_extension (m : Nat) (old : Finset (Z × Inner m))
    (base : Fills 4 (Box gz flipRel) (fun v => v.1 = 0 ∨ v ∈ old)) :
    ∃ S : Finset (Y × (Z × Inner m)),
      S.card = old.card + 6*(2*m)+39 ∧
      (∀ v, v.2.1 ∈ ([0,1,2,4] : List Z) → (v ∈ S ↔ v.1 = 0 ∧ v.2 ∈ old)) ∧
      Fills 4 (Box gy (Box gz flipRel)) (fun v => v.2.1 = 0 ∨ v ∈ S) := by
  have ir (s : Inner m) : ¬flipRel s s := by
    rintro (⟨i,hi,he⟩|⟨i,hi,he⟩) <;> exact (Finset.erase_ssubset hi).ne he.symm
  have two : Fills 2 flipRel (· ∈ pairFin m) := by
    simpa only [mem_pairFin] using pairSeeds_fills m
  obtain ⟨S,hc,hm,hf⟩ := lift_marked flipRel ∅ (pairFin m) old ir
    (mem_pairFin.mpr (Or.inl rfl)) origin_fills two base
  rw [card_pairFin] at hc
  exact ⟨S,by omega,hm,hf⟩

end Hypercube.Extension
