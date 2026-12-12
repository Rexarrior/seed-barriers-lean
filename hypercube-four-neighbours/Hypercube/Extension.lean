import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-! Cartesian-product lifting for the marked eight-coordinate extension. -/
namespace Hypercube.Extension

set_option maxRecDepth 8192

abbrev Rel (V : Type*) := V → V → Prop

def Box {A B : Type*} (a : Rel A) (b : Rel B) : Rel (A × B) :=
  fun p q => (a p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ b p.2 q.2)

def Closed {V : Type*} (r : Nat) (g : Rel V) (P : V → Prop) : Prop :=
  ∀ v (s : List V), s.Nodup → r ≤ s.length → (∀ w ∈ s, g v w ∧ P w) → P v

def Fills {V : Type*} (r : Nat) (g : Rel V) (S : V → Prop) : Prop :=
  ∀ P, Closed r g P → (∀ v, S v → P v) → ∀ v, P v

variable {A B : Type*} {a : Rel A} {b : Rel B} {P : A × B → Prop}

/-- Pool neighbours in the two Cartesian factors. -/
theorem pool {r : Nat} (closed : Closed r (Box a b) P) (u : A) (v : B)
    (s : List A) (t : List B) (hs : s.Nodup) (ht : t.Nodup)
    (h : r ≤ s.length + t.length)
    (ha : ∀ i ∈ s, i ≠ u ∧ a u i ∧ P (i,v))
    (hb : ∀ j ∈ t, b v j ∧ P (u,j)) : P (u,v) := by
  let l := s.map (fun i => (i,v))
  let m := t.map (fun j => (u,j))
  apply closed (u,v) (l ++ m)
  · apply List.nodup_append'.mpr
    refine ⟨List.Nodup.map (fun _ _ h => congrArg Prod.fst h) hs,
      List.Nodup.map (fun _ _ h => congrArg Prod.snd h) ht, ?_⟩
    intro w hw hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,_,he⟩ := List.mem_map.mp hm
    exact (ha i hi).1 (congrArg Prod.fst he).symm
  · simpa [l,m] using h
  · intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      exact ⟨Or.inl ⟨(ha i hi).2.1,rfl⟩,(ha i hi).2.2⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact ⟨Or.inr ⟨rfl,(hb j hj).1⟩,(hb j hj).2⟩

/-- Full adjacent fibres lower the internal threshold by their number. -/
theorem lower {r k : Nat} (closed : Closed r (Box a b) P) (u : A) (s : List A)
    (hs : s.Nodup) (h : r ≤ s.length + k)
    (ha : ∀ i ∈ s, i ≠ u ∧ a u i ∧ ∀ v, P (i,v)) :
    Closed k b (fun v => P (u,v)) := by
  intro v t ht hc hn
  exact pool closed u v s t hs ht (by omega)
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1,(ha i hi).2.2 v⟩) hn

def bits (d : Nat) : Rel (Fin (2^d)) :=
  fun u v => ∃ i : Fin d, v.val = u.val ^^^ 2^i.val

abbrev Z := Fin 8
abbrev Y := Fin 256
abbrev gz : Rel Z := bits 3
abbrev gy : Rel Y := bits 8

instance {d} (u v : Fin (2^d)) : Decidable (bits d u v) :=
  inferInstanceAs (Decidable (∃ i : Fin d, _))

def Aux {X : Type*} (origin : X) (L : X → Prop) (v : Z × X) : Prop :=
  ((v.1 = 3 ∨ v.1 = 6) ∧ L v.2) ∨ (v.1 = 5 ∧ v.2 = origin)

private theorem enum8 (p : Z → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2)
    (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) : ∀ i, p i := by
  intro i
  fin_cases i <;> assumption

theorem aux_fills {X : Type*} {g : Rel X} {o : X} {L : X → Prop}
    (ho : L o) (one : Fills 1 g (· = o)) (two : Fills 2 g L) :
    Fills 3 (Box gz g) (fun v => v.1 = 0 ∨ Aux o L v) := by
  intro P closed seeds
  have zero : ∀ x, P (0,x) := fun x => seeds _ (Or.inl rfl)
  have three : ∀ x, L x → P (3,x) :=
    fun x hx => seeds _ (Or.inr (Or.inl ⟨Or.inl rfl,hx⟩))
  have six : ∀ x, L x → P (6,x) :=
    fun x hx => seeds _ (Or.inr (Or.inl ⟨Or.inr rfl,hx⟩))
  have five : P (5,o) := seeds _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have step (z : Z) (x : X) (s : List Z) (hs : s.Nodup) (hc : 3 ≤ s.length)
      (ha : ∀ i ∈ s, i ≠ z ∧ gz z i) (hp : ∀ i ∈ s, P (i,x)) : P (z,x) :=
    pool closed z x s [] hs (by simp) (by simpa using hc)
      (fun i hi => ⟨(ha i hi).1,(ha i hi).2,hp i hi⟩) (by simp)
  have twoL (x) (hx : L x) : P (2,x) := by
    apply step 2 x [0,3,6] (by decide) (by decide) (by decide)
    simp [zero, three x hx, six x hx]
  have twoF : ∀ x, P (2,x) := by
    apply two _ (lower closed 2 [0] (by decide) (by decide) ?_) twoL
    simpa using And.intro (by decide : (0 : Z) ≠ 2) (And.intro (by decide : gz 2 0) zero)
  have byTwo (z i : Z) (hadj : i ≠ z ∧ gz z i) (full : ∀ x, P (i,x))
      (hs : ∀ x, L x → P (z,x)) : ∀ x, P (z,x) := by
    apply two _ (lower closed z [i] (by simp) (by simp) ?_) hs
    simpa using And.intro hadj.1 (And.intro hadj.2 full)
  have threeF := byTwo 3 2 (by decide) twoF three
  have sixF := byTwo 6 2 (by decide) twoF six
  have byOne (z : Z) (s : List Z) (hs : s.Nodup) (hc : 3 ≤ s.length + 1)
      (ha : ∀ i ∈ s, i ≠ z ∧ gz z i) (hp : ∀ i ∈ s, ∀ x, P (i,x))
      (base : P (z,o)) : ∀ x, P (z,x) := by
    apply one _ (lower closed z s hs hc (fun i hi => ⟨(ha i hi).1,(ha i hi).2,hp i hi⟩))
    rintro x rfl
    exact base
  have oneF : ∀ x, P (1,x) := by
    apply byOne 1 [0,3] (by decide) (by decide) (by decide) (by simp [zero,threeF])
    apply step 1 o [0,3,5] (by decide) (by decide) (by decide)
    simp [zero,threeF,five]
  have fourF : ∀ x, P (4,x) := by
    apply byOne 4 [0,6] (by decide) (by decide) (by decide) (by simp [zero,sixF])
    apply step 4 o [0,6,5] (by decide) (by decide) (by decide)
    simp [zero,sixF,five]
  have sevenF : ∀ x, P (7,x) := by
    apply byOne 7 [3,6] (by decide) (by decide) (by decide) (by simp [threeF,sixF])
    apply step 7 o [3,6,5] (by decide) (by decide) (by decide)
    simp [threeF,sixF,five]
  have fiveF (x) : P (5,x) := by
    apply step 5 x [1,4,7] (by decide) (by decide) (by decide)
    simp [oneF,fourF,sevenF]
  rintro ⟨z,x⟩
  exact enum8 (fun z => P (z,x)) (zero x) (oneF x) (twoF x) (threeF x)
    (fourF x) (fiveF x) (sixF x) (sevenF x) z


/-- The support representation of an even cube has two coordinates per pair. -/
abbrev Inner (m : Nat) := Finset (Fin m × Bool)

def flipRel {C : Type*} [DecidableEq C] (s t : Finset C) : Prop :=
  (∃ i ∈ s, t = s.erase i) ∨ ∃ i ∈ t, s = t.erase i

def pairSet {m : Nat} (i : Fin m) : Inner m := {(i,false),(i,true)}

def pairSeeds (m : Nat) (s : Inner m) : Prop := s = ∅ ∨ ∃ i, s = pairSet i

theorem origin_fills {C : Type*} [DecidableEq C] : Fills 1 (flipRel (C := C)) (· = ∅) := by
  intro P hc hs s
  induction s using Finset.induction_on with
  | empty => exact hs _ rfl
  | @insert i s hi ih =>
    apply hc _ [s] (by simp) (by simp)
    intro w hw
    obtain rfl : w = s := by simpa using hw
    exact ⟨Or.inl ⟨i,Finset.mem_insert_self _ _, (Finset.erase_insert hi).symm⟩, ih⟩

theorem pairSeeds_fills (m : Nat) : Fills 2 flipRel (pairSeeds m) := by
  intro P hc hs
  have empty : P ∅ := hs _ (Or.inl rfl)
  have single (i : Fin m) (b : Bool) : P {(i,b)} := by
    have seed := hs (pairSet i) (Or.inr ⟨i,rfl⟩)
    have ne : (∅ : Inner m) ≠ pairSet i := by
      intro e
      have mem : (i,true) ∈ pairSet i := by simp [pairSet]
      rw [← e] at mem
      exact Finset.notMem_empty _ mem
    apply hc _ [∅,pairSet i] (by simp [ne]) (by simp)
    have down : flipRel {(i,b)} ∅ := Or.inl ⟨(i,b),by simp, by simp⟩
    have up : flipRel {(i,b)} (pairSet i) := by
      right
      exact ⟨(i,!b),by cases b <;> simp [pairSet],by ext ⟨j,t⟩; cases b <;> cases t <;> simp [pairSet]⟩
    simp [down,up,empty,seed]
  intro s
  refine s.strongInductionOn (p := P) ?_
  intro s ih
  by_cases h : 1 < s.card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
    have ne : s.erase a ≠ s.erase b := by
      intro he
      have mem : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab,ha⟩
      rw [← he] at mem
      exact Finset.notMem_erase _ _ mem
    apply hc _ [s.erase a,s.erase b] (by simp [ne]) (by simp)
    have all (i) (hi : i ∈ s) : flipRel s (s.erase i) ∧ P (s.erase i) :=
      ⟨Or.inl ⟨i,hi,rfl⟩,ih _ (Finset.erase_ssubset hi)⟩
    simp [all a ha, all b hb]
  · by_cases he : s = ∅
    · simpa [he] using empty
    · have : s.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
      obtain ⟨⟨i,b⟩,rfl⟩ := Finset.card_eq_one.mp this
      exact single i b

theorem closed_map {V W : Type*} {g : Rel V} {h : Rel W} {P : W → Prop}
    {r : Nat} (hc : Closed r h P) (f : V → W) (inj : Function.Injective f)
    (adj : ∀ v w, g v w → h (f v) (f w)) : Closed r g (fun v => P (f v)) := by
  intro v s hs hk ha
  apply hc (f v) (s.map f) (hs.map inj) (by simpa using hk)
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact ⟨adj _ _ (ha i hi).1,(ha i hi).2⟩

def leaves : List Y := [3,5,9,48,80,144]
def stars : List Y := [0,1,3,5,9,16,48,80,144]

def paid {X : Type*} (o : X) (L : X → Prop) (old : Z × X → Prop)
    (patch : Z × Y → Prop) (v : Y × (Z × X)) : Prop :=
  (v.1 = 0 ∧ old v.2) ∨ (v.1 ∈ leaves ∧ Aux o L v.2) ∨
    (patch (v.2.1,v.1) ∧ v.2.2 = o)

private theorem full_stars {X : Type*} {g : Rel X} {o : X} {L : X → Prop}
    {old : Z × X → Prop} {patch : Z × Y → Prop}
    (ho : L o) (one : Fills 1 g (· = o)) (two : Fills 2 g L)
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ old v))
    (P : Y × (Z × X) → Prop) (hc : Closed 4 (Box gy (Box gz g)) P)
    (hs : ∀ v, v.2.1 = 0 ∨ paid o L old patch v → P v) :
    ∀ y ∈ stars, ∀ v, P (y,v) := by
  have zero : ∀ v, P (0,v) := by
    apply base _ (lower hc 0 [] (by simp) (by decide) (by simp))
    intro v hv
    exact hs _ (hv.imp_right (fun h => Or.inl ⟨rfl,h⟩))
  have fromLeaf (y : Y) (hy : y ∈ leaves) (v : Z × X) (hv : Aux o L v) : P (y,v) :=
    hs _ (Or.inr (Or.inr (Or.inl ⟨hy,hv⟩)))
  have flood (y i : Y) (hi : i ≠ y ∧ gy y i) (full : ∀ v, P (i,v))
      (ready : ∀ v, Aux o L v → P (y,v)) : ∀ v, P (y,v) := by
    refine aux_fills ho one two _ (lower hc y [i] (by simp) (by simp) ?_) ?_
    · simpa using And.intro hi.1 (And.intro hi.2 full)
    · intro v hv
      exact hv.elim (fun h => hs _ (Or.inl h)) (ready v)
  have center (y : Y) (s : List Y) (hy : (0 : Y) ≠ y ∧ gy y 0)
      (hd : s.Nodup) (hn : 4 ≤ s.length)
      (hadj : ∀ i ∈ s, i ≠ y ∧ gy y i ∧ (i = 0 ∨ i ∈ leaves)) : ∀ v, P (y,v) := by
    apply flood y 0 hy zero
    intro v hv
    apply pool hc y v s [] hd (by simp) (by simpa using hn) ?_ (by simp)
    intro i hi
    obtain ⟨ne,ad,hl⟩ := hadj i hi
    refine ⟨ne,ad,?_⟩
    rcases hl with rfl|hl
    · exact zero v
    · exact fromLeaf _ hl _ hv
  have c1 := center 1 [0,3,5,9] (by decide) (by decide) (by decide) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro i (rfl|rfl|rfl|rfl) <;> decide)
  have c2 := center 16 [0,48,80,144] (by decide) (by decide) (by decide) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro i (rfl|rfl|rfl|rfl) <;> decide)
  have layout : ∀ y ∈ stars, y = 0 ∨ y = 1 ∨ y = 16 ∨
      (y ∈ leaves ∧ (1 ≠ y ∧ gy y 1 ∨ 16 ≠ y ∧ gy y 16)) := by
    simp only [stars,List.mem_cons,List.mem_nil_iff,or_false]
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  intro y hy
  rcases layout y hy with rfl|rfl|rfl|⟨hl,ha|ha⟩
  · exact zero
  · exact c1
  · exact c2
  · exact flood _ _ ha c1 (fromLeaf _ hl)
  · exact flood _ _ ha c2 (fromLeaf _ hl)


private def starRank (y : Y) : Nat := (0x07070606060605050606050505050402070606050605050406050504050404030606050505050404050504040404030106050504050404030504040304030302060605050505040405050404040403010605050405040403050404030403030205050404040403030404030303030200050404030403030204030302030202010606050505050404050504040404030106050504050404030504040304030302050504040404030304040303030302000504040304030302040303020302020105050404040403030404030303030200050404030403030204030302030202010404030303030202030302020202010002030102010200010102000100010000 >>> (8*y.val)) % 256

private def flipY (y : Y) (i : Fin 8) : Y :=
  ⟨y.val ^^^ 2^i.val, Nat.xor_lt_two_pow (n := 8) y.isLt
    (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

private def starParents (y : Y) : Nat := (0x0a0a13130b0b1d1c0a0a15140d0c052e010a0213010b031d010a0215010d05250a0a13130b0b1e1c0a0a16140e0c0637010a0213010b031e010a0216010e06260a0a13130b0b1d1c0a0a15140d0c052f010a0213010b031d010a0215010d05250a0a13130b0b1f1c0a0a17140f0c0700010a0213010b031f010a0217010f07270a0a13130b0b1d1c0a0a15140d0c052e010a0213010b031d010a0215010d05250a0a13130b0b1e1c0a0a16140e0c0600010a0213010b031e010a0216010e06260a0a13130b0b1d1c0a0a15140d0c0500010a0213010b031d010a0215010d05250a0a13130b0b1c1c0a0a14140c0c04000a0113020b0100030a01000200010000 >>> (8*y.val)) % 256

private def starI (y : Y) : Fin 8 := Fin.ofNat 8 (starParents y / 8)
private def starJ (y : Y) : Fin 8 := Fin.ofNat 8 (starParents y % 8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private def starCheck (y : Y) : Bool := decide (y ∈ stars ∨
    flipY y (starI y) ≠ flipY y (starJ y) ∧ starRank (flipY y (starI y)) < starRank y ∧
    starRank (flipY y (starJ y)) < starRank y)

private theorem starWitness (y : Y) : starCheck y = true := by
  have cert : (List.range 256).all (fun n => starCheck (Fin.ofNat 256 n)) = true := by rfl
  simpa using List.all_eq_true.mp cert y.val (List.mem_range.mpr y.isLt)

theorem stars_fill : Fills 2 gy (· ∈ stars) := by
  intro P hc hs y
  induction ht : starRank y using Nat.strong_induction_on generalizing y with
  | h t ih =>
    rcases of_decide_eq_true (starWitness y) with hy|⟨hij,hi,hj⟩
    · exact hs _ hy
    · have act (k : Fin 8) (hk : starRank (flipY y k) < starRank y) :
          gy y (flipY y k) ∧ P (flipY y k) :=
        ⟨⟨k,rfl⟩,ih _ (ht ▸ hk) _ rfl⟩
      apply hc y [flipY y (starI y),flipY y (starJ y)] (by simp [hij]) (by simp)
      simp [act _ hi,act _ hj]

/-- At each outer Hamming weight the already full smaller-weight layers
supply at least one of the three neighbours required in the plane. -/
theorem plane_three : Fills 3 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars) := by
  intro P hc hs
  have zero : ∀ y, P (0,y) := fun y => hs _ (Or.inl rfl)
  have extend (z i : Z) (h : i ≠ z ∧ gz z i) (full : ∀ y, P (i,y)) : ∀ y, P (z,y) := by
    refine stars_fill _ (lower hc z [i] (by simp) (by simp) ?_) ?_
    · simpa using And.intro h.1 (And.intro h.2 full)
    · intro y hy
      exact hs _ (Or.inr hy)
  have p1 := extend 1 0 (by decide) zero
  have p2 := extend 2 0 (by decide) zero
  have p4 := extend 4 0 (by decide) zero
  have p3 := extend 3 1 (by decide) p1
  have p5 := extend 5 1 (by decide) p1
  have p6 := extend 6 2 (by decide) p2
  have p7 := extend 7 3 (by decide) p3
  rintro ⟨z,y⟩
  exact enum8 (fun z => P (z,y)) (zero y) (p1 y) (p2 y) (p3 y) (p4 y)
    (p5 y) (p6 y) (p7 y) z

private def reorder {X : Type*} : X × (Z × Y) → Y × (Z × X) :=
  fun p => (p.2.2,p.2.1,p.1)

private theorem plane_closed {X : Type*} {g : Rel X} {P : Y × (Z × X) → Prop}
    (hc : Closed 4 (Box gy (Box gz g)) P) :
    Closed 4 (Box g (Box gz gy)) (fun v => P (reorder v)) := by
  apply closed_map hc reorder
  · rintro ⟨x,z,y⟩ ⟨x',z',y'⟩ h
    simpa [reorder, and_comm, and_left_comm, and_assoc] using h
  · rintro ⟨x,z,y⟩ ⟨x',z',y'⟩ (⟨hx,hp⟩ | ⟨rfl,⟨hz,he⟩|⟨he,hy⟩⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact Or.inr ⟨rfl, Or.inr ⟨rfl,hx⟩⟩
    · exact Or.inr ⟨he, Or.inl ⟨hz,rfl⟩⟩
    · exact Or.inl ⟨hy,Prod.ext he rfl⟩

/-- The extension from an arbitrary marked base, stated on Cartesian factors.
The finite patch certificate is supplied in the eleven-dimensional plane. -/
theorem extension {X : Type*} {g : Rel X} {o : X} {L : X → Prop}
    {old : Z × X → Prop} {patch : Z × Y → Prop}
    (loopless : ∀ x, ¬g x x) (ho : L o) (one : Fills 1 g (· = o)) (two : Fills 2 g L)
    (base : Fills 4 (Box gz g) (fun v => v.1 = 0 ∨ old v))
    (patchOK : Fills 4 (Box gz gy) (fun v => v.1 = 0 ∨ v.2 ∈ stars ∨ patch v)) :
    Fills 4 (Box gy (Box gz g)) (fun v => v.2.1 = 0 ∨ paid o L old patch v) := by
  intro P hc hs
  have star := full_stars ho one two base P hc hs
  have hp := plane_closed hc
  let Q : X → Prop := fun x => ∀ v : Z × Y, P (v.2,v.1,x)
  have free (x : X) (v : Z × Y) (hv : v.1 = 0 ∨ v.2 ∈ stars) : P (v.2,v.1,x) :=
    hv.elim (fun h => hs _ (Or.inl h)) (fun h => star _ h _)
  have start : Q o := by
    apply patchOK _ (lower hp o [] (by simp) (by simp) (by simp))
    intro v hv
    rcases hv with hz|hy|h
    · exact free o v (Or.inl hz)
    · exact free o v (Or.inr hy)
    · exact hs _ (Or.inr (Or.inr (Or.inr ⟨h,rfl⟩)))
  have walk : Closed 1 g Q := by
    intro x s _ hn hall
    cases s with
    | nil => simp at hn
    | cons i t =>
      obtain ⟨h,full⟩ := hall i (by simp)
      have ne : i ≠ x := fun he => loopless x (he ▸ h)
      apply plane_three _ (lower hp x [i] (by simp) (by simp) ?_) (free x)
      simpa [Q,reorder] using And.intro ne (And.intro h full)
  have all := one Q walk (fun _ he => he ▸ start)
  rintro ⟨y,z,x⟩
  exact all x (z,y)

end Hypercube.Extension
