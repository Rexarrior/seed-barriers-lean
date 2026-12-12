import Hypercube.ExteriorBaseSpec
import Hypercube.MarkedTransport
import Hypercube.ExteriorPatch
import Hypercube.Alignment
import Hypercube.SyncTime

/-! Bounded coordinate sections of the centred marked exterior. -/
namespace Hypercube.ExteriorSections
open Extension
open MarkedFamily (Cube adj zeroCube wordEquiv word_edge)
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

set_option maxRecDepth 8192

noncomputable section

/-- The suffix consists of an even base and a sequence of eight-coordinate blocks. -/
abbrev Width (m : ℕ) : ℕ → ℕ
  | 0 => 2*m
  | k+1 => Width m k + 8

theorem width_eq (m k : ℕ) : Width m k = 2*m + 8*k := by
  induction k with
  | zero => simp [Width]
  | succ k ih => rw [Width,ih,Nat.mul_succ,Nat.add_assoc]

private theorem width_even (m k : ℕ) : Width m k % 2 = 0 := by
  rw [width_eq]
  omega

private def pairCoords (m : ℕ) : Fin (2*m) ≃ Fin m × Bool where
  toFun j := (⟨j.val/2, by have := j.isLt; omega⟩, decide (j.val%2 = 1))
  invFun p := ⟨2*p.1.val + p.2.toNat, by have := p.1.isLt; cases p.2 <;> (simp_all <;> omega)⟩
  left_inv j := by
    apply Fin.ext
    change 2*(j.val/2) + (decide (j.val%2=1)).toNat = j.val
    by_cases h : j.val % 2 = 1 <;> simp [h] <;> omega
  right_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b <;> (change (2*i.val + _) / 2 = i.val; simp <;> omega)
    · cases b <;> (change decide ((2*i.val + _) % 2 = 1) = _; simp)

private def pairs {n : ℕ} (a : Cube n) : Prop :=
  a = zeroCube ∨ ∃ i : ℕ, 2*i+1 < n ∧ ∀ j, a j = decide (j.val / 2 = i)

private def supportChart (m : ℕ) : Inner m ≃ Cube (2*m) where
  toFun s j := decide (pairCoords m j ∈ s)
  invFun x := Finset.univ.filter (fun c => x ((pairCoords m).symm c))
  left_inv s := by ext c; simp
  right_inv x := by funext j; simp

private theorem supportEdge {m} {a b : Inner m} (h : flipRel a b) :
    adj (2*m) (supportChart m a) (supportChart m b) := by
  have erase_edge (s : Inner m) (c) (hc : c ∈ s) :
      adj (2*m) (supportChart m s) (supportChart m (s.erase c)) := by
    apply MarkedFamily.adj_of_diffOne
    refine ⟨(pairCoords m).symm c, ?_, ?_⟩
    · simp [supportChart, hc]
    · intro j hj
      have hne : pairCoords m j ≠ c :=
        fun e => hj ((Equiv.eq_symm_apply _).mpr e)
      simp [supportChart,hne]
  rcases h with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩
  · exact erase_edge _ _ hc
  · exact (erase_edge _ _ hc).symm

private theorem supportEmpty (m : ℕ) : supportChart m ∅ = zeroCube := by
  funext j
  simp [supportChart]

private theorem supportPair {m} (i : Fin m) (j : Fin (2*m)) :
    supportChart m (pairSet i) j = decide (j.val / 2 = i.val) := by
  change decide (pairCoords m j ∈ pairSet i) = _
  rw [decide_eq_decide]
  unfold pairSet
  cases h : pairCoords m j with
  | mk p b =>
    have hp : p.val = j.val/2 := congrArg (fun c : Fin m × Bool => c.1.val) h.symm
    cases b <;> simp [← hp, Fin.ext_iff]

private theorem supportPairs {m} (a : Inner m) :
    pairSeeds m a ↔ pairs (supportChart m a) := by
  constructor
  · rintro (rfl | ⟨i,rfl⟩)
    · exact Or.inl (supportEmpty m)
    · exact Or.inr ⟨i.val,by have := i.isLt; omega,supportPair i⟩
  · rintro (h | ⟨i,hib,hi⟩)
    · exact Or.inl ((supportChart m).injective (h.trans (supportEmpty m).symm))
    · let i : Fin m := ⟨i,by omega⟩
      exact Or.inr ⟨i,(supportChart m).injective (funext fun j => (hi j).trans (supportPair i j).symm)⟩

/-- Points differing from the centre on either no coordinates or one full adjacent pair. -/
def nearPair {n : ℕ} (b x : Cube n) : Prop := pairs (fun j => xor (x j) (b j))

private def centeredChart {m} (b : Cube (2*m)) : Inner m ≃ Cube (2*m) :=
  (supportChart m).trans (Alignment.change (Equiv.refl _) b)

private theorem centeredZero {m} (b : Cube (2*m)) : centeredChart b ∅ = b := by
  simp [centeredChart,supportEmpty,Alignment.change]

private theorem centeredNear {m} (b : Cube (2*m)) (a : Inner m) :
    pairSeeds m a ↔ nearPair b (centeredChart b a) := by
  rw [supportPairs]
  have h : (fun j => xor (centeredChart b a j) (b j)) = supportChart m a := by
    funext j
    simp [centeredChart,Alignment.change]
  simp only [nearPair,h]

private theorem centeredEdge {m} {b : Cube (2*m)} {s t : Inner m} (h : flipRel s t) :
    adj (2*m) (centeredChart b s) (centeredChart b t) :=
  Alignment.change_adj _ _ (supportEdge h)

private theorem transportFills {V W} {r : ℕ} {g : Rel V} {h : Rel W}
    {S : V → Prop} {T : W → Prop} (e : V ≃ W) (fill : Fills r g S)
    (edge : ∀ a b, g a b → h (e a) (e b)) (start : ∀ a, S a → T (e a)) :
    Fills r h T := by
  intro P hc hs w
  obtain ⟨v,rfl⟩ := e.surjective w
  exact fill _ (closed_map hc e e.injective edge) (fun a ha => hs _ (start a ha)) v

private theorem nearPairFills {m} (b : Cube (2*m)) : Fills 2 (adj (2*m)) (nearPair b) :=
  transportFills (centeredChart b) (pairSeeds_fills m)
    (fun _ _ => centeredEdge) (fun a => (centeredNear b a).mp)

private theorem pointFills {m} (b : Cube (2*m)) : Fills 1 (adj (2*m)) (· = b) :=
  transportFills (centeredChart b) origin_fills
    (fun _ _ => centeredEdge) (by rintro _ rfl; exact centeredZero b)

/-- Lift the centre by appending zero coordinates in every eight-block. -/
def centre {m : ℕ} (b : Cube (2*m)) : (k : ℕ) → Cube (Width m k)
  | 0 => b
  | k+1 => Fin.append (centre b k) (zeroCube : Cube 8)

private def stepChart (n : ℕ) :
    Y × (Z × Cube n) ≃ Cube 3 × Cube (n+8) :=
  (show Y × (Z × Cube n) ≃ Z × (Cube n × Y) from
    { toFun := fun p => (p.2.1,p.2.2,p.1)
      invFun := fun p => (p.2.2,p.1,p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    ((wordEquiv 3).prodCongr (((Equiv.refl _).prodCongr (wordEquiv 8)).trans
      (Fin.appendEquiv n 8)))

@[simp] private theorem stepChart_apply {n} (y : Y) (z : Z) (x : Cube n) :
    stepChart n (y,z,x) = (wordEquiv 3 z, Fin.append x (wordEquiv 8 y)) := rfl

private theorem stepEdge {n} {a b : Y × (Z × Cube n)}
    (h : Box gy (Box gz (adj n)) a b) :
    Box (adj 3) (adj (n+8)) (stepChart n a) (stepChart n b) := by
  rcases a with ⟨y,z,x⟩
  rcases b with ⟨v,w,t⟩
  rcases h with ⟨hy,hp⟩|⟨he,⟨hz,hx⟩|⟨hz,hx⟩⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact Or.inr ⟨rfl, MarkedFamily.appendWithin _ (word_edge hy)⟩
  · change y = v at he
    change x = t at hx
    subst v; subst t
    exact Or.inl ⟨word_edge hz,rfl⟩
  · change y = v at he
    change z = w at hz
    subst v; subst w
    exact Or.inr ⟨rfl,MarkedFamily.appendAcross _ hx⟩

private def oldChart (n : ℕ) : Z × Cube n ≃ Cube 3 × Cube n :=
  (wordEquiv 3).prodCongr (Equiv.refl _)


private def nearFin {n : ℕ} (b : Cube n) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter (nearPair b)

private def oldEmb (n : ℕ) : (Cube 3 × Cube n) ↪ (Y × (Z × Cube n)) :=
  ⟨fun v => (0,(oldChart n).symm v),
    fun _ _ h => (oldChart n).symm.injective (congrArg Prod.snd h)⟩

private def patchEmb {n : ℕ} (b : Cube n) : (Z × Y) ↪ (Y × (Z × Cube n)) :=
  ⟨fun v => (v.2,v.1,b),
    fun _ _ h => Prod.ext (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h)⟩

private def rawPaid {n : ℕ} (b : Cube n) (S : Finset (Cube 3 × Cube n)) :
    Finset (Y × (Z × Cube n)) := by
  classical
  exact (S.map (oldEmb n) ∪ leaves.toFinset ×ˢ auxFin b (nearFin b)) ∪
    Patch.points.map (patchEmb b)

private def stepPaid {n : ℕ} (b : Cube n) (S : Finset (Cube 3 × Cube n)) :
    Finset (Cube 3 × Cube (n+8)) :=
  (rawPaid b S).map (stepChart n).toEmbedding

private theorem mem_rawOld {n : ℕ} (S : Finset (Cube 3 × Cube n)) (y : Y) (z : Z)
    (x : Cube n) : (y,z,x) ∈ S.map (oldEmb n) ↔ y = 0 ∧ (wordEquiv 3 z,x) ∈ S := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp h
    have hz : (oldChart n).symm v = (z,x) := congrArg Prod.snd he
    have hv' : (oldChart n) ((oldChart n).symm v) ∈ S := by simpa using hv
    rw [hz] at hv'
    exact ⟨(congrArg Prod.fst he).symm,hv'⟩
  · rintro ⟨rfl,h⟩
    refine Finset.mem_map.mpr ⟨(oldChart n) (z,x),h,?_⟩
    change (0,(oldChart n).symm ((oldChart n) (z,x))) = (0,z,x)
    rw [Equiv.symm_apply_apply]

private theorem mem_rawPatch {n : ℕ} (b x : Cube n) (y : Y) (z : Z) :
    (y,z,x) ∈ Patch.points.map (patchEmb b) ↔ Patch.contains (z,y) ∧ x = b := by
  constructor
  · intro h
    obtain ⟨⟨w,u⟩,hp,he⟩ := Finset.mem_map.mp h
    change (u,w,b) = (y,z,x) at he
    obtain ⟨rfl,e⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(Patch.mem_points _).mp hp,rfl⟩
  · rintro ⟨hp,rfl⟩
    exact Finset.mem_map.mpr ⟨(z,y),(Patch.mem_points _).mpr hp,rfl⟩

private theorem mem_stepPaid {n : ℕ} (b : Cube n) (S : Finset (Cube 3 × Cube n))
    (y : Y) (z : Z) (x : Cube n) :
    (wordEquiv 3 z, Fin.append x (wordEquiv 8 y)) ∈ stepPaid b S ↔
      (y = 0 ∧ (wordEquiv 3 z,x) ∈ S) ∨
      (y ∈ leaves ∧ (((z = 3 ∨ z = 6) ∧ nearPair b x) ∨ (z = 5 ∧ x = b))) ∨
      (Patch.contains (z,y) ∧ x = b) := by
  classical
  change stepChart n (y,z,x) ∈ stepPaid b S ↔ _
  rw [stepPaid, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [rawPaid,Finset.mem_union,mem_rawOld,mem_rawPatch,Finset.mem_product,
    List.mem_toFinset,auxFin,Finset.mem_insert,Prod.mk.injEq,Finset.mem_singleton,
    nearFin,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

/-- Paid sites of the marked exterior, with any supplied base and centre. -/
def paidSites {m : ℕ} (b : Cube (2*m)) (S : Finset (Cube 3 × Cube (2*m))) :
    (k : ℕ) → Finset (Cube 3 × Cube (Width m k))
  | 0 => S
  | k+1 => stepPaid (centre b k) (paidSites b S k)

theorem paidSites_fills {m : ℕ} (b : Cube (2*m)) (S : Finset (Cube 3 × Cube (2*m)))
    (base : Fills 4 (Box (adj 3) (adj (2*m))) (fun v => v.1 = zeroCube ∨ v ∈ S)) (k : ℕ) :
    Fills 4 (Box (adj 3) (adj (Width m k)))
      (fun v => v.1 = zeroCube ∨ v ∈ paidSites b S k) := by
  induction k with
  | zero => exact base
  | succ k ih =>
    let c := centre b k
    have old : Fills 4 (Box gz (adj (Width m k)))
        (fun v => v.1 = 0 ∨ (wordEquiv 3 v.1,v.2) ∈ paidSites b S k) := by
      intro P hc hs w
      let e := oldChart (Width m k)
      have h := ih (fun v => P (e.symm v))
        (closed_map hc e.symm e.symm.injective (by
          intro a b hab
          rcases hab with ⟨h,he⟩ | ⟨he,h⟩
          · left
            exact ⟨MarkedFamily.outer_edge (by simpa [e,oldChart] using h),he⟩
          · right
            exact ⟨congrArg (wordEquiv 3).symm he,h⟩)) (by
          intro a ha
          apply hs
          rcases ha with h|h
          · left
            apply (wordEquiv 3).injective
            change (wordEquiv 3) ((wordEquiv 3).symm a.1) = wordEquiv 3 0
            simpa only [Equiv.apply_symm_apply,MarkedFamily.word_zero] using h
          · right
            simpa [e,oldChart] using h) (e w)
      simpa using h
    have evenFills (n : ℕ) (u : Cube n) (j : ℕ) (he : n = 2*j) :
        Fills 1 (adj n) (· = u) ∧ Fills 2 (adj n) (nearPair u) := by
      subst n
      exact ⟨pointFills u,nearPairFills u⟩
    obtain ⟨one,two⟩ := evenFills (Width m k) c (m+4*k) (by rw [width_eq]; omega)
    have fill := Extension.extension (g := adj (Width m k)) (o := c)
      (L := nearPair c) (fun _ h => h.ne rfl) (Or.inl (by funext j; simp))
      one two old Patch.fills
    apply transportFills (stepChart (Width m k)) fill (fun _ _ => stepEdge)
    rintro ⟨y,z,x⟩ (hz|hs)
    · left
      change z = 0 at hz
      subst z
      exact MarkedFamily.word_zero 3
    · exact Or.inr ((mem_stepPaid c (paidSites b S k) y z x).mpr hs)

private theorem append_eq {n k} {a b : Cube n} {x y : Cube k}
    (h : Fin.append a x = Fin.append b y) : a = b ∧ x = y := by
  constructor
  · funext j
    simpa using congrFun h (Fin.castAdd k j)
  · funext j
    simpa using congrFun h (Fin.natAdd n j)

@[simp] private theorem append_zero {n k} :
    Fin.append (zeroCube : Cube n) (zeroCube : Cube k) = zeroCube := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

private theorem pairs_append {n : ℕ} (hn : n % 2 = 0) (a : Cube n) (y : Cube 8) :
    pairs (Fin.append a y) ↔
      (pairs a ∧ y = zeroCube) ∨ (a = zeroCube ∧ pairs y) := by
  constructor
  · rintro (he | ⟨i,hib,hi⟩)
    · obtain ⟨ha,hy⟩ := append_eq (he.trans append_zero.symm)
      exact Or.inl ⟨Or.inl ha,hy⟩
    · by_cases h : 2*i < n
      · left
        refine ⟨Or.inr ⟨i,by omega,fun j => ?_⟩,?_⟩
        · simpa using hi (Fin.castAdd 8 j)
        · funext j
          have hj := hi (Fin.natAdd n j)
          have hn : (n+j.val)/2 ≠ i := by omega
          simpa [hn] using hj
      · right
        refine ⟨?_, Or.inr ⟨i-n/2,by omega,fun j => ?_⟩⟩
        · funext j
          have hj := hi (Fin.castAdd 8 j)
          have hn : j.val/2 ≠ i := by have := j.isLt; omega
          simpa [hn] using hj
        · have hj := hi (Fin.natAdd n j)
          have he : ((n+j.val)/2 = i) ↔ j.val/2 = i-n/2 := by omega
          simpa [he] using hj
  · rintro (⟨ha,rfl⟩ | ⟨rfl,hy⟩)
    · rcases ha with rfl | ⟨i,hib,hi⟩
      · exact Or.inl append_zero
      · right
        refine ⟨i,by omega,fun j => Fin.addCases (fun u => ?_) (fun u => ?_) j⟩
        · simpa using hi u
        · have hn : (n+u.val)/2 ≠ i := by omega
          simp [hn]
    · rcases hy with rfl | ⟨i,hib,hi⟩
      · exact Or.inl append_zero
      · right
        refine ⟨n/2+i,by omega,fun j => Fin.addCases (fun u => ?_) (fun u => ?_) j⟩
        · have hn : u.val/2 ≠ n/2+i := by have := u.isLt; omega
          simp [hn]
        · have he : ((n+u.val)/2 = n/2+i) ↔ u.val/2 = i := by omega
          simpa [he] using hi u

private theorem nearPair_append {n : ℕ} (b a : Cube n) (y : Cube 8) (hn : n % 2 = 0) :
    nearPair (Fin.append b zeroCube) (Fin.append a y) ↔
      (nearPair b a ∧ y = zeroCube) ∨ (a = b ∧ pairs y) := by
  have split : (fun j => xor (Fin.append a y j) (Fin.append b zeroCube j)) =
      Fin.append (fun j => xor (a j) (b j)) y := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  have hz : (fun j => xor (a j) (b j)) = zeroCube ↔ a = b := by
    constructor
    · intro h
      funext j
      simpa using congrFun h j
    · rintro rfl
      funext j
      simp
  simp only [nearPair, split, pairs_append hn, hz]

/-- A choice of the eight-blocks to retain. The base is always retained. -/
inductive Blocks : ℕ → ℕ → Type
  | nil : Blocks 0 0
  | drop : Blocks s k → Blocks s (k+1)
  | keep : Blocks s k → Blocks (s+1) (k+1)

/-- Insert zero blocks at the omitted positions. -/
def Blocks.embed {m s k : ℕ} (p : Blocks s k) : Cube (Width m s) → Cube (Width m k) :=
  match p with
  | .nil => id
  | .drop p => fun a => Fin.append (p.embed a) (zeroCube : Cube 8)
  | .keep p => fun a =>
      Fin.append (p.embed ((Fin.appendEquiv _ 8).symm a).1) ((Fin.appendEquiv _ 8).symm a).2

@[simp] theorem Blocks.embed_keep {m s k : ℕ} (p : Blocks s k)
    (a : Cube (Width m s)) (y : Cube 8) :
    (Blocks.keep p).embed (m := m) (Fin.append a y) = Fin.append (p.embed a) y := by
  let e := Fin.appendEquiv (α := Bool) (Width m s) 8
  change Fin.append (p.embed (e.symm (e (a,y))).1) (e.symm (e (a,y))).2 = Fin.append (p.embed a) y
  rw [Equiv.symm_apply_apply]

theorem Blocks.embed_injective {m s k : ℕ} (p : Blocks s k) :
    Function.Injective (p.embed (m := m)) := by
  induction p with
  | nil => exact Function.injective_id
  | drop p ih => exact fun _ _ h => ih (append_eq h).1
  | keep p ih =>
    intro a b h
    obtain ⟨⟨x,u⟩,rfl⟩ := (Fin.appendEquiv (Width m _) 8).surjective a
    obtain ⟨⟨y,v⟩,rfl⟩ := (Fin.appendEquiv (Width m _) 8).surjective b
    change (p.keep.embed (m := m) (Fin.append x u)) = p.keep.embed (m := m) (Fin.append y v) at h
    rw [embed_keep,embed_keep] at h
    obtain ⟨hxy,rfl⟩ := append_eq h
    rw [ih hxy]

@[simp] theorem Blocks.embed_centre {m s k : ℕ} (p : Blocks s k) (b : Cube (2*m)) :
    p.embed (centre b s) = centre b k := by
  induction p with
  | nil => rfl
  | drop p ih => exact congrArg (fun a => Fin.append a (zeroCube : Cube 8)) ih
  | keep p ih => simp only [centre,embed_keep,ih]

theorem Blocks.embed_nearPair {m s k : ℕ} (p : Blocks s k) (b : Cube (2*m))
    (a : Cube (Width m s)) (h : nearPair (centre b s) a) :
    nearPair (centre b k) (p.embed a) := by
  induction p with
  | nil => exact h
  | drop p ih =>
    exact (nearPair_append (centre b _) (p.embed a) zeroCube (width_even _ _)).mpr (Or.inl ⟨ih a h,rfl⟩)
  | keep p ih =>
    obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv (Width m _) 8).surjective a
    change nearPair (Fin.append (centre b _) zeroCube) (Fin.append x y) at h
    rw [centre,show Fin.appendEquiv _ 8 (x,y) = Fin.append x y from rfl,embed_keep]
    rcases (nearPair_append _ _ _ (by rw [width_eq]; omega)).mp h with ⟨hx,rfl⟩ | ⟨rfl,hy⟩
    · exact (nearPair_append _ _ _ (by rw [width_eq]; omega)).mpr (Or.inl ⟨ih _ hx,rfl⟩)
    · exact (nearPair_append _ _ _ (by rw [width_eq]; omega)).mpr (Or.inr ⟨p.embed_centre b,hy⟩)

/-- The retained exterior contains the smaller marked construction. -/
theorem Blocks.embed_paid {m s k : ℕ} (p : Blocks s k) (b : Cube (2*m))
    (S : Finset (Cube 3 × Cube (2*m))) (z : Cube 3) (a : Cube (Width m s))
    (h : (z,a) ∈ paidSites b S s) : (z,p.embed a) ∈ paidSites b S k := by
  induction p with
  | nil => exact h
  | drop p ih =>
    obtain ⟨w,rfl⟩ := (wordEquiv 3).surjective z
    have hc := (mem_stepPaid (centre b _) (paidSites b S _) 0 w (p.embed a)).mpr
      (Or.inl ⟨rfl,ih a h⟩)
    simpa only [paidSites,embed,MarkedFamily.word_zero] using hc
  | keep p ih =>
    obtain ⟨w,rfl⟩ := (wordEquiv 3).surjective z
    obtain ⟨⟨x,v⟩,rfl⟩ := (Fin.appendEquiv (Width m _) 8).surjective a
    obtain ⟨y,rfl⟩ := (wordEquiv 8).surjective v
    change (wordEquiv 3 w, Fin.append x (wordEquiv 8 y)) ∈ stepPaid _ _ at h
    change (wordEquiv 3 w,p.keep.embed (Fin.append x (wordEquiv 8 y))) ∈ stepPaid _ _
    rw [embed_keep,mem_stepPaid] at ⊢
    rcases (mem_stepPaid _ _ _ _ _).mp h with ⟨hy,hx⟩ | ⟨hy,hx⟩ | ⟨hp,rfl⟩
    · exact Or.inl ⟨hy,ih _ hx⟩
    · refine Or.inr (Or.inl ⟨hy,?_⟩)
      rcases hx with ⟨hw,hn⟩|⟨hw,rfl⟩
      · exact Or.inl ⟨hw,p.embed_nearPair b _ hn⟩
      · exact Or.inr ⟨hw,p.embed_centre b⟩
    · exact Or.inr (Or.inr ⟨hp,p.embed_centre b⟩)

theorem dist_append {n k : ℕ} (a b : Cube n) (x y : Cube k) :
    Time.dist (Fin.append a x) (Fin.append b y) = Time.dist a b + Time.dist x y := by
  classical
  unfold Time.dist
  let l := Finset.univ.filter (fun i => a i ≠ b i)
  let r := Finset.univ.filter (fun i => x i ≠ y i)
  have he : Finset.univ.filter (fun i => Fin.append a x i ≠ Fin.append b y i) =
      (l.disjSum r).map finSumFinEquiv.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> simp [l,r,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  rw [he,Finset.card_map,Finset.card_disjSum]

@[simp] private theorem dist_self {n} (x : Cube n) : Time.dist x x = 0 := by
  simp [Time.dist]

private theorem dist_pos {n} {a b : Cube n} (h : a ≠ b) : 0 < Time.dist a b := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h'
    exact h (funext h')
  apply Finset.card_pos.mpr
  exact ⟨i,by simp [hi]⟩

theorem dist_le_width {n} (a b : Cube n) : Time.dist a b ≤ n := by
  unfold Time.dist
  simpa using Finset.card_filter_le Finset.univ (fun i => a i ≠ b i)

private theorem dist_one_iff {n} {a b : Cube n} : Time.dist a b = 1 ↔ adj n a b := by
  classical
  unfold Time.dist
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i,hi⟩
    have mem (j : Fin n) : a j ≠ b j ↔ j = i := by
      simpa using Finset.ext_iff.mp hi j
    exact MarkedFamily.adj_of_diffOne ⟨i,(mem i).mpr rfl,fun j hj => by
      by_contra hn
      exact hj ((mem j).mp hn)⟩
  · intro h
    obtain ⟨i,hi,rest⟩ := MarkedFamily.diffOne_of_adj h
    refine ⟨i,?_⟩
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj,rest j hj]

theorem Blocks.embed_dist {m s k : ℕ} (p : Blocks s k) (a b : Cube (Width m s)) :
    Time.dist (p.embed a) (p.embed b) = Time.dist a b := by
  induction p with
  | nil => rfl
  | drop p ih => simp only [embed,dist_append,dist_self,Nat.add_zero,ih]
  | keep p ih =>
    obtain ⟨⟨x,u⟩,rfl⟩ := (Fin.appendEquiv (Width m _) 8).surjective a
    obtain ⟨⟨y,v⟩,rfl⟩ := (Fin.appendEquiv (Width m _) 8).surjective b
    change Time.dist (p.keep.embed (Fin.append x u)) (p.keep.embed (Fin.append y v)) =
      Time.dist (Fin.append x u) (Fin.append y v)
    simp only [embed_keep,dist_append,ih]

theorem exists_blocks {m : ℕ} (b : Cube (2*m)) {k : ℕ} (x : Cube (Width m k)) :
    ∃ (s : ℕ) (p : Blocks s k) (u : Cube (Width m s)),
      s ≤ Time.dist x (centre b k) ∧ p.embed u = x := by
  induction k with
  | zero => exact ⟨0,.nil,x,Nat.zero_le _,rfl⟩
  | succ k ih =>
    obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.appendEquiv (Width m k) 8).surjective x
    obtain ⟨s,p,u,hs,hu⟩ := ih a
    by_cases hy : y = zeroCube
    · subst y
      refine ⟨s,.drop p,u,?_,congrArg (fun a => Fin.append a (zeroCube : Cube 8)) hu⟩
      change s ≤ Time.dist (Fin.append a (zeroCube : Cube 8)) (Fin.append (centre b k) zeroCube)
      simpa [dist_append] using hs
    · refine ⟨s+1,.keep p,Fin.append u y,?_,?_⟩
      · change s+1 ≤ Time.dist (Fin.append a y) (Fin.append (centre b k) zeroCube)
        rw [dist_append]
        have := dist_pos hy
        omega
      · rw [Blocks.embed_keep,hu]
        rfl

private theorem concatEdge {n k : ℕ} {a b : Cube n × Cube k}
    (h : Box (adj n) (adj k) a b) : adj (n+k) (Fin.append a.1 a.2) (Fin.append b.1 b.2) := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  rcases h with ⟨ha,rfl⟩ | ⟨rfl,hx⟩
  · exact MarkedFamily.appendAcross _ ha
  · exact MarkedFamily.appendWithin _ hx

/-- A target of distance at most three is in a percolating section of dimension
at most 37. The image of its free face is within distance 34 of the centre. -/
theorem bounded_section {m k : ℕ} (hm : 2*m ≤ 10) (b : Cube (2*m))
    (S : Finset (Cube 3 × Cube (2*m)))
    (base : Fills 4 (Box (adj 3) (adj (2*m))) (fun v => v.1 = zeroCube ∨ v ∈ S))
    (z : Cube 3) (x : Cube (Width m k))
    (hx : Time.dist (Fin.append z x) (Fin.append zeroCube (centre b k)) ≤ 3) :
    ∃ (s : ℕ) (p : Blocks s k) (u : Cube (Width m s)),
      s ≤ 3 ∧ 3 + Width m s ≤ 37 ∧ p.embed u = x ∧
      (∀ a : Cube (Width m s),
        Time.dist (Fin.append (zeroCube : Cube 3) (p.embed a)) (Fin.append zeroCube (centre b k)) ≤ 34) ∧
      (∀ a w, (w,a) ∈ paidSites b S s → (w,p.embed a) ∈ paidSites b S k) ∧
      Fills 4 (adj (3+Width m s))
        (fun v => let a := (Fin.appendEquiv 3 (Width m s)).symm v
                  a.1 = zeroCube ∨ a ∈ paidSites b S s) := by
  rw [dist_append] at hx
  obtain ⟨s,p,u,hs,he⟩ := exists_blocks b x
  have hs' : s ≤ 3 := by omega
  have hw : Width m s ≤ 34 := by rw [width_eq]; omega
  refine ⟨s,p,u,hs',by omega,he,?_,fun a w => p.embed_paid b S w a,?_⟩
  · intro a
    rw [dist_append,dist_self,Nat.zero_add,← p.embed_centre b,p.embed_dist]
    exact (dist_le_width _ _).trans hw
  · exact transportFills (Fin.appendEquiv 3 (Width m s)) (paidSites_fills b S base s)
      (fun _ _ h => concatEdge h) (by intro a ha; simpa using ha)

/-- Coordinate embedding of a section into the whole exterior cube. -/
def Blocks.fullEmbed {m s k : ℕ} (p : Blocks s k) (v : Cube (3+Width m s)) :
    Cube (3+Width m k) :=
  let a := (Fin.appendEquiv 3 (Width m s)).symm v
  Fin.append a.1 (p.embed a.2)

@[simp] theorem Blocks.fullEmbed_append {m s k : ℕ} (p : Blocks s k) (z : Cube 3)
    (a : Cube (Width m s)) : p.fullEmbed (Fin.append z a) = Fin.append z (p.embed a) := by
  change Fin.append ((Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _ (z,a))).1
    (p.embed ((Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _ (z,a))).2) = _
  rw [Equiv.symm_apply_apply]

theorem Blocks.fullEmbed_injective {m s k : ℕ} (p : Blocks s k) :
    Function.Injective (p.fullEmbed (m := m)) := by
  intro u v h
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 3 (Width m s)).surjective u
  obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.appendEquiv 3 (Width m s)).surjective v
  change p.fullEmbed (Fin.append a x) = p.fullEmbed (Fin.append b y) at h
  rw [fullEmbed_append,fullEmbed_append] at h
  obtain ⟨rfl,he⟩ := append_eq h
  rw [p.embed_injective he]

theorem Blocks.fullEmbed_adj {m s k : ℕ} (p : Blocks s k) {u v : Cube (3+Width m s)}
    (h : adj (3+Width m s) u v) : adj (3+Width m k) (p.fullEmbed u) (p.fullEmbed v) := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 3 (Width m s)).surjective u
  obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.appendEquiv 3 (Width m s)).surjective v
  have hh := dist_one_iff.mpr h
  change Time.dist (Fin.append a x) (Fin.append b y) = 1 at hh
  rw [dist_append] at hh
  change adj _ (p.fullEmbed (Fin.append a x)) (p.fullEmbed (Fin.append b y))
  rw [← dist_one_iff,fullEmbed_append,fullEmbed_append,dist_append,p.embed_dist]
  exact hh

/-- A percolating section through a suffix target, with its free face close to the centre. -/
def HasSection {n : ℕ} (center : Cube n) (paid : Finset (Cube 3 × Cube n)) (x : Cube n) : Prop :=
  ∃ w, 3+w ≤ 37 ∧ ∃ e : Cube w ↪ Cube n, ∃ E : Finset (Cube 3 × Cube w),
    (∀ {a b}, adj w a b → adj n (e a) (e b)) ∧ x ∈ Set.range e ∧
    (∀ a, Time.dist (e a) center ≤ 34) ∧ (∀ v ∈ E, (v.1,e v.2) ∈ paid) ∧
    Fills 4 (Box (adj 3) (adj w)) (fun v => v.1 = zeroCube ∨ v ∈ E)

theorem hasSection {m k : ℕ} (hm : 2*m ≤ 10) (b : Cube (2*m))
    (S : Finset (Cube 3 × Cube (2*m)))
    (base : Fills 4 (Box (adj 3) (adj (2*m))) (fun v => v.1 = zeroCube ∨ v ∈ S))
    (x : Cube (Width m k)) (hx : Time.dist x (centre b k) ≤ 3) :
    HasSection (centre b k) (paidSites b S k) x := by
  obtain ⟨s,p,u,hs,hu⟩ := exists_blocks b x
  have hw : Width m s ≤ 34 := by rw [width_eq]; omega
  refine ⟨Width m s,by omega,⟨p.embed,p.embed_injective⟩,paidSites b S s,?_,⟨u,hu⟩,
    ?_,?_,paidSites_fills b S base s⟩
  · intro a a' h
    apply dist_one_iff.mp
    exact (p.embed_dist a a').trans (dist_one_iff.mpr h)
  · intro a
    change Time.dist (p.embed a) (centre b k) ≤ 34
    rw [← p.embed_centre b,p.embed_dist]
    exact (dist_le_width _ _).trans hw
  · exact fun v hv => p.embed_paid b S v.1 v.2 hv

private theorem nearFin_card {m : ℕ} (b : Cube (2*m)) :
    (nearFin b).card = m+1 := by
  have he : nearFin b = (pairFin m).map (centeredChart b).toEmbedding := by
    ext x
    obtain ⟨a,rfl⟩ := (centeredChart b).surjective x
    simpa [nearFin,mem_pairFin] using (centeredNear b a).symm
  rw [he,Finset.card_map,card_pairFin]

private theorem stepPaid_card {m : ℕ} (b : Cube (2*m)) (S : Finset (Cube 3 × Cube (2*m))) :
    (stepPaid b S).card = S.card + 6*(2*m)+39 := by
  classical
  let L := nearFin b
  let P := leaves.toFinset ×ˢ auxFin b L
  let O := S.map (oldEmb (2*m))
  let C := Patch.points.map (patchEmb b)
  have oldLeaf : Disjoint O P := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨y,z,x⟩ ho hp
    obtain ⟨rfl,_⟩ := (mem_rawOld S y z x).mp ho
    exact (by decide : (0 : Y) ∉ leaves)
      (List.mem_toFinset.mp (Finset.mem_product.mp hp).1)
  have fromLeaves : ∀ y ∈ leaves, y ∈ stars := by decide
  have patchRest : Disjoint (O ∪ P) C := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨y,z,x⟩ h hp
    have notStar := (Patch.restricted ((mem_rawPatch b x y z).mp hp).1).2
    apply notStar
    rcases Finset.mem_union.mp h with ho|hl
    · obtain ⟨rfl,_⟩ := (mem_rawOld S y z x).mp ho
      exact (by decide : (0 : Y) ∈ stars)
    · exact fromLeaves _ (List.mem_toFinset.mp (Finset.mem_product.mp hl).1)
  have auxCard : (auxFin b L).card = 2*L.card+1 := by
    have h : (5,b) ∉ ({3,6} : Finset Z) ×ˢ L := by
      simp [show (5 : Z) ≠ 3 by decide,show (5 : Z) ≠ 6 by decide]
    simp [auxFin,Finset.card_insert_of_notMem h,show (3 : Z) ≠ 6 by decide,
      Finset.card_product]
  change ((O ∪ P ∪ C).map _).card = _
  rw [Finset.card_map,Finset.card_union_of_disjoint patchRest,
    Finset.card_union_of_disjoint oldLeaf]
  simp only [O,P,C,Finset.card_map,Finset.card_product,Patch.card_points,auxCard,
    show leaves.toFinset.card = 6 by decide,L,nearFin_card]
  omega

private theorem stepPaid_card_even {n : ℕ} (m : ℕ) (hn : n = 2*m)
    (b : Cube n) (S : Finset (Cube 3 × Cube n)) :
    (stepPaid b S).card = S.card + 6*n+39 := by
  subst n
  exact stepPaid_card b S

private theorem mem_stepPaid_special {n : ℕ} (b : Cube n) (S : Finset (Cube 3 × Cube n))
    (y : Y) (z : Z) (x : Cube n)
    (hz : wordEquiv 3 z = zeroCube ∨ adj 3 zeroCube (wordEquiv 3 z)) :
    (wordEquiv 3 z, Fin.append x (wordEquiv 8 y)) ∈ stepPaid b S ↔
      y = 0 ∧ (wordEquiv 3 z,x) ∈ S := by
  rw [mem_stepPaid]
  refine ⟨?_,Or.inl⟩
  have special := MarkedFamily.outer_special hz
  rintro (h|⟨_,h⟩|⟨h,_⟩)
  · exact h
  · rcases h with ⟨rfl|rfl,_⟩|⟨rfl,_⟩ <;> contradiction
  · exact ((Patch.restricted h).1 special).elim

private theorem nearPair_dist {n : ℕ} {a b : Cube n} (h : nearPair b a) :
    Time.dist a b ≤ 2 := by
  rcases h with hz | ⟨i,hi,he⟩
  · have eq : a = b := by funext j; simpa using congrFun hz j
    simp [eq]
  · let j₀ : Fin n := ⟨2*i,by omega⟩
    let j₁ : Fin n := ⟨2*i+1,hi⟩
    have le : Finset.univ.filter (fun j => a j ≠ b j) ⊆ {j₀,j₁} := by
      intro j hj
      have ne : a j ≠ b j := (Finset.mem_filter.mp hj).2
      have hv : j.val/2 = i := by
        have h : xor (a j) (b j) = decide (j.val / 2 = i) := he j
        have ht : xor (a j) (b j) = true := by simpa using ne
        rw [ht] at h
        exact of_decide_eq_true h.symm
      have dj : j.val = 2*i ∨ j.val = 2*i+1 := by omega
      rcases dj with h|h
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h)))
    apply (Finset.card_le_card le).trans
    simp [show j₀ ≠ j₁ by intro h; have := congrArg Fin.val h; dsimp [j₀,j₁] at this; omega]

private theorem stepPaid_localized {n : ℕ} (b : Cube n) (S : Finset (Cube 3 × Cube n))
    (hS : ∀ z x, (z,x) ∈ S → Time.dist (Fin.append z x) (Fin.append zeroCube b) ≤ 8)
    (z : Cube 3) (x : Cube (n+8)) (hx : (z,x) ∈ stepPaid b S) :
    Time.dist (Fin.append z x) (Fin.append zeroCube (Fin.append b (zeroCube : Cube 8))) ≤ 8 := by
  obtain ⟨⟨a,v⟩,rfl⟩ := (Fin.appendEquiv n 8).surjective x
  obtain ⟨y,rfl⟩ := (wordEquiv 8).surjective v
  obtain ⟨w,rfl⟩ := (wordEquiv 3).surjective z
  change (wordEquiv 3 w, Fin.append a (wordEquiv 8 y)) ∈ stepPaid b S at hx
  change Time.dist (Fin.append (wordEquiv 3 w) (Fin.append a (wordEquiv 8 y)))
    (Fin.append zeroCube (Fin.append b zeroCube)) ≤ 8
  rw [dist_append,dist_append]
  rcases (mem_stepPaid b S y w a).mp hx with ⟨rfl,h⟩ | ⟨hy,h⟩ | ⟨h,rfl⟩
  · simpa only [MarkedFamily.word_zero,dist_self,Nat.add_zero,← dist_append] using hS _ _ h
  · have wy : Time.dist (wordEquiv 8 y) zeroCube ≤ 2 := by
      have cert : leaves.all (fun y => decide (Time.dist (Hypercube.bits 8 y.val) zeroCube ≤ 2)) = true :=
        by decide
      exact of_decide_eq_true (List.all_eq_true.mp cert y hy)
    have wz := dist_le_width (wordEquiv 3 w) zeroCube
    rcases h with ⟨_,ha⟩ | ⟨_,rfl⟩
    · have := nearPair_dist ha
      omega
    · simp only [dist_self,Nat.zero_add]
      omega
  · rw [dist_self,Nat.zero_add]
    let within (p : Z × Y) :=
      Time.dist (Hypercube.bits 3 p.1.val) zeroCube + Time.dist (Hypercube.bits 8 p.2.val) zeroCube ≤ 8
    have cert : Patch.sites.all (fun n => decide (within (Extension.decode n))) = true := by decide
    have checked := of_decide_eq_true (List.all_eq_true.mp cert _ h)
    rw [Patch.decode_encode] at checked
    exact checked

/-- A marked exterior with the common centre and bounded sections used by odd gluing. -/
structure Family (n q : ℕ) extends MarkedFamily.Family n where
  width_ge : 4 ≤ n
  center : Cube n
  localized : ∀ z x, (z,x) ∈ paid →
    Time.dist (Fin.append z x) (Fin.append zeroCube center) ≤ 8
  lowWeight : Time.dist (fun i : Fin 4 => center (Fin.castLE width_ge i)) zeroCube = q
  centerZeros : ∀ j : Fin n, 12 ≤ n → n-8 ≤ j.val → center j = false
  section_at : ∀ x, Time.dist x center ≤ 3 → HasSection center paid x

private def helperAt {m : ℕ} (a : Cube (2*m)) : (k : ℕ) → Cube (Width m k) :=
  centre a

private theorem centre_low {m : ℕ} (b : Cube (2*m)) (k : ℕ)
    (j : Fin (Width m k)) (hj : j.val < 2*m) :
    centre b k j = b ⟨j.val,hj⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin (Width m k) := ⟨j.val,by have := width_eq m k; omega⟩
    have eq : j = Fin.castAdd 8 i := Fin.ext rfl
    calc
      centre b (k+1) j = centre b (k+1) (Fin.castAdd 8 i) := congrArg _ eq
      _ = centre b k i := Fin.append_left _ _ i
      _ = b ⟨j.val,hj⟩ := ih i hj

private theorem centre_zeros {m : ℕ} (hm : 2*m ≤ 10) (b : Cube (2*m)) (k : ℕ)
    (j : Fin (Width m k)) (hd : 12 ≤ Width m k) (hj : Width m k-8 ≤ j.val) :
    centre b k j = false := by
  cases k with
  | zero => change 12 ≤ 2*m at hd; omega
  | succ k =>
    have hk : Width m (k+1) = Width m k+8 := rfl
    let i : Fin 8 := ⟨j.val-Width m k,by have := j.isLt; omega⟩
    have eq : j = Fin.natAdd (Width m k) i := Fin.ext (by
      change j.val = Width m k + (j.val-Width m k)
      omega)
    rw [eq,centre,Fin.append_right]

private theorem paid_cost {m q : ℕ} (B : Base m q) (k : ℕ) :
    (paidSites B.center B.paid k).card ≤ Budget.marked (Width m k) := by
  induction k with
  | zero => exact B.cost
  | succ k ih =>
    have hw : Width m k = 2*(m+4*k) := by rw [width_eq]; omega
    change (stepPaid (centre B.center k) (paidSites B.center B.paid k)).card ≤
      Budget.marked (Width m k+8)
    rw [stepPaid_card_even _ hw]
    have hb := Budget.marked_step (m+4*k)
    rw [← hw] at hb
    omega

private theorem paid_localized {m q : ℕ} (B : Base m q) (k : ℕ)
    (z : Cube 3) (x : Cube (Width m k)) (hx : (z,x) ∈ paidSites B.center B.paid k) :
    Time.dist (Fin.append z x) (Fin.append zeroCube (centre B.center k)) ≤ 8 := by
  induction k generalizing z with
  | zero => exact B.localized _ _ hx
  | succ k ih => exact stepPaid_localized _ _ ih _ _ hx

private theorem paid_placed {m q : ℕ} (B : Base m q) (k : ℕ) (i : Fin 4) :
    (B.outer i,helperAt (B.helper i) k) ∈ paidSites B.center B.paid k := by
  induction k with
  | zero => exact B.placed i
  | succ k ih =>
    obtain ⟨z,hz⟩ := (wordEquiv 3).surjective (B.outer i)
    have hold : (wordEquiv 3 z,helperAt (B.helper i) k) ∈ paidSites B.center B.paid k := by
      rw [hz]
      exact ih
    have h := (mem_stepPaid (centre B.center k) (paidSites B.center B.paid k)
      0 z (helperAt (B.helper i) k)).mpr (Or.inl ⟨rfl,hold⟩)
    simpa only [paidSites,helperAt,centre,MarkedFamily.word_zero,hz] using h

private theorem paid_only {m q : ℕ} (B : Base m q) (k : ℕ)
    (v : Cube 3 × Cube (Width m k)) (hv : v ∈ paidSites B.center B.paid k)
    (ha : adj 3 zeroCube v.1) : ∃ i, v = (B.outer i,helperAt (B.helper i) k) := by
  induction k with
  | zero => exact B.only v hv ha
  | succ k ih =>
    obtain ⟨z,hz⟩ := (wordEquiv 3).surjective v.1
    obtain ⟨⟨a,y⟩,hy⟩ := (Fin.appendEquiv (Width m k) 8).surjective v.2
    obtain ⟨w,rfl⟩ := (wordEquiv 8).surjective y
    have eq : v = (wordEquiv 3 z, Fin.append a (wordEquiv 8 w)) := Prod.ext hz.symm hy.symm
    rw [eq] at hv ha ⊢
    obtain ⟨rfl,h⟩ := (mem_stepPaid_special _ _ w z a (Or.inr ha)).mp hv
    obtain ⟨i,hi⟩ := ih _ h ha
    obtain ⟨hzi,hxi⟩ := Prod.mk.inj hi
    refine ⟨i,Prod.ext hzi ?_⟩
    change Fin.append a (wordEquiv 8 (0 : Y)) = Fin.append (helperAt (B.helper i) k) zeroCube
    rw [hxi,MarkedFamily.word_zero]

private theorem paid_outside {m q : ℕ} (B : Base m q) (k : ℕ)
    (v : Cube 3 × Cube (Width m k)) (hv : v ∈ paidSites B.center B.paid k) :
    v.1 ≠ zeroCube := by
  induction k with
  | zero => exact B.outside v hv
  | succ k ih =>
    intro he
    obtain ⟨z,hz⟩ := (wordEquiv 3).surjective v.1
    obtain ⟨⟨a,y⟩,hy⟩ := (Fin.appendEquiv (Width m k) 8).surjective v.2
    obtain ⟨w,rfl⟩ := (wordEquiv 8).surjective y
    have eq : v = (wordEquiv 3 z, Fin.append a (wordEquiv 8 w)) := Prod.ext hz.symm hy.symm
    rw [eq] at hv he
    exact ih _ ((mem_stepPaid_special _ _ w z a (Or.inl he)).mp hv).2 he

/-- Assemble the full marked exterior from a certified base, retaining the same centre,
marks, and uniform section bounds at every extension. -/
def ofBase {m q : ℕ} (B : Base m q) (k : ℕ) : Family (Width m k) q where
  paid := paidSites B.center B.paid k
  cost := paid_cost B k
  fills := paidSites_fills B.center B.paid B.fills k
  outer := B.outer
  helper i := helperAt (B.helper i) k
  placed := paid_placed B k
  single := B.single
  low i j h := by
    rw [helperAt,centre_low _ _ _ (h.trans_le B.width_ge)]
    exact B.low i _ h
  zeros i := centre_zeros B.width_le (B.helper i) k
  only := paid_only B k
  outside := paid_outside B k
  width_ge := by rw [width_eq]; have := B.width_ge; omega
  center := centre B.center k
  localized := paid_localized B k
  lowWeight := by
    have he : (fun i : Fin 4 => centre B.center k
        (Fin.castLE (show 4 ≤ Width m k by rw [width_eq]; have := B.width_ge; omega) i)) =
        (fun i : Fin 4 => B.center (Fin.castLE B.width_ge i)) := by
      funext i
      exact centre_low _ _ _ (i.isLt.trans_le B.width_ge)
    rw [he]
    exact B.lowWeight
  centerZeros := centre_zeros B.width_le B.center k
  section_at := hasSection B.width_le B.center B.paid B.fills

/-- Every even suffix width at least four has exactly one base width in
{4, 6, 8, 10} congruent to it modulo eight. -/
def familyOfBases (n q : ℕ) (hn : 4 ≤ n) (he : Even n)
    (bases : ∀ m, 2 ≤ m → m ≤ 5 → Base m q) : Family n q := by
  let m := (n/2-2)%4+2
  let k := (n/2-2)/4
  have hn' : n = Width m k := by
    obtain ⟨a,ha⟩ := he
    rw [width_eq]
    dsimp [m,k]
    omega
  rw [hn']
  exact ofBase (bases m (by dsimp [m]; omega) (by dsimp [m]; omega)) k

end
end Hypercube.ExteriorSections
