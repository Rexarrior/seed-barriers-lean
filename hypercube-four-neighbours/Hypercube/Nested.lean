import Hypercube.Dynamics
import Hypercube.MarkedCore
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Nested optimal sets at thresholds one, two and three on dimensions divisible by six.
The six-coordinate layout is from Noel, Lemma 3.1, arXiv:2604.15534.
The times below certify the successive label increases for each of the three thresholds. -/
namespace Hypercube.Nested
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
abbrev Cube (d : ℕ) := Fin d → Bool
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V} {r : ℕ}
private abbrev Active (G : SimpleGraph V) (r : ℕ) (A : Set V) (v : V) :=
  v ∈ Hypercube.Eventually G r A
structure Frame (k t : ℕ) (G : SimpleGraph V) where
  site : Cube k × Cube t ↪ V
  across : ∀ {a b x}, (hypercube k).Adj a b → G.Adj (site (a,x)) (site (b,x))
  within : ∀ {a x y}, (hypercube t).Adj x y → G.Adj (site (a,x)) (site (a,y))

variable {k t : ℕ} (F : Frame k t G)
abbrev Full (r : ℕ) (a : Cube k) := ∀ x, Active G r A (F.site (a,x))

def Support (r : ℕ) (a : Cube k) (B : Finset (Cube k)) : Prop :=
  ∀ b ∈ B, (hypercube k).Adj a b ∧ Full (r := r) (A := A) F b

private theorem combine (a : Cube k) (x : Cube t) (B : Finset (Cube k))
    (hB : Support (r := r) (A := A) F a B) (D : Finset (Cube t))
    (hD : ∀ y ∈ D, (hypercube t).Adj x y ∧ Active G r A (F.site (a,y)))
    (hc : r ≤ B.card + D.card) : Active G r A (F.site (a,x)) := by
  classical
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ h => congrArg Prod.fst (F.site.injective h)⟩
  let g : Cube t ↪ V := ⟨fun y => F.site (a,y), fun _ _ h => congrArg Prod.snd (F.site.injective h)⟩
  have hd : Disjoint (B.map f) (D.map g) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨y,_,he⟩ := Finset.mem_map.mp hw'
    exact (hB b hb).1.ne (congrArg Prod.fst (F.site.injective he))
  apply Hypercube.eventually_spread (B.map f ∪ D.map g)
  · simpa [Finset.card_union_of_disjoint hd] using hc
  · intro w hw
    rcases Finset.mem_union.mp hw with hb | hy
    · obtain ⟨b,hin,rfl⟩ := Finset.mem_map.mp hb
      exact ⟨F.across (hB b hin).1, (hB b hin).2 x⟩
    · obtain ⟨y,hin,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨F.within (hD y hin).1,(hD y hin).2⟩

/-- Full external neighbours lower the effective threshold in a fibre. -/
theorem fill (a : Cube k) (S : Set (Cube t)) (j : ℕ)
    (hs : ∀ x ∈ S, Active G r A (F.site (a,x))) (hp : Percolates (hypercube t) j S)
    (B : Finset (Cube k)) (hB : Support (r := r) (A := A) F a B) (hc : r ≤ B.card + j) :
    Full (r := r) (A := A) F a := by
  classical
  have lift (n : ℕ) : ∀ x ∈ infectIter (hypercube t) j S n, Active G r A (F.site (a,x)) := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      intro x hx
      rcases hx with hx | hx
      · exact ih x hx
      · let U := (hypercube t).neighborSet x ∩ infectIter (hypercube t) j S n
        change j ≤ U.ncard at hx
        apply combine F a x B hB U.toFinset
        · intro y hy
          have hm := Set.mem_toFinset.mp hy
          exact ⟨hm.1, ih y hm.2⟩
        · rw [← Set.ncard_eq_toFinset_card']
          omega
  intro x
  obtain ⟨n,h⟩ := hp x
  exact lift n x h

/-- Higher-labelled neighbours supply every site of the next seed set. -/
theorem copy (a : Cube k) (x : Cube t) (B : Finset (Cube k)) (hc : r ≤ B.card)
    (h : ∀ b ∈ B, (hypercube k).Adj a b ∧ Active G r A (F.site (b,x))) :
    Active G r A (F.site (a,x)) := by
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ e => congrArg Prod.fst (F.site.injective e)⟩
  apply Hypercube.eventually_spread (B.map f) (by simpa using hc)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
  exact ⟨F.across (h b hb).1,(h b hb).2⟩

private theorem diffAdj {d} {u v : Cube d} (h : DiffOne u v) : (hypercube d).Adj u v := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i,hi,hh⟩⟩

private theorem adjDiff {d} {u v : Cube d} (h : (hypercube d).Adj u v) : DiffOne u v := by
  rcases h.2 with huv | ⟨i,hi,rest⟩
  · exact huv
  · exact ⟨i,Ne.symm hi,fun j hj => (rest j hj).symm⟩

private theorem appendAcross {a b : Cube k} (x : Cube t) (h : (hypercube k).Adj a b) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append b x) := by
  obtain ⟨i,hi,hr⟩ := adjDiff h
  apply diffAdj
  refine ⟨Fin.castAdd t i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q hq => ?_) (fun q _ => ?_) j
  · simp only [Fin.append_left]
    exact hr q (fun e => hq (congrArg (Fin.castAdd t) e))
  · simp

private theorem appendWithin (a : Cube k) {x y : Cube t} (h : (hypercube t).Adj x y) :
    (hypercube (k+t)).Adj (Fin.append a x) (Fin.append a y) := by
  obtain ⟨i,hi,hr⟩ := adjDiff h
  apply diffAdj
  refine ⟨Fin.natAdd k i, by simpa using hi, ?_⟩
  intro j
  refine Fin.addCases (fun q _ => ?_) (fun q hq => ?_) j
  · simp
  · simp only [Fin.append_right]
    exact hr q (fun e => hq (congrArg (Fin.natAdd k) e))

private theorem appendInj {u v : Cube k} {x y : Cube t} (h : Fin.append u x = Fin.append v y) :
    u = v ∧ x = y := by
  constructor
  · funext i; simpa using congrFun h (Fin.castAdd t i)
  · funext i; simpa using congrFun h (Fin.natAdd k i)

private def frame (t : ℕ) : Frame 6 t (hypercube (6+t)) where
  site := (Fin.appendEquiv 6 t).toEmbedding
  across := fun h => appendAcross _ h
  within := fun h => appendWithin _ h
inductive Derives (r k : ℕ) (initial : Cube k → ℕ) :
    Cube k → ℕ → Prop
  | start (a) : Derives r k initial a (initial a)
  | lower {a i j} : j ≤ i → Derives r k initial a i → Derives r k initial a j
  | fill {a j} (B : Finset (Cube k)) : Derives r k initial a j → r ≤ B.card + j →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives r k initial b r) →
      Derives r k initial a r
  | raise {a j} (B : Finset (Cube k)) : j < r → r ≤ B.card →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives r k initial b (j+1)) →
      Derives r k initial a (j+1)
def sites (r : ℕ) (S : ℕ → Set (Cube t)) (j : ℕ) : Set (Cube t) :=
  if j < r then S j else Set.univ

theorem label_sound (S : ℕ → Set (Cube t))
    (nested : ∀ i j, i ≤ j → j < r → S i ⊆ S j)
    (perc : ∀ j ≤ r, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ r)
    (placed : ∀ a x, x ∈ S (initial a) → F.site (a,x) ∈ A)
    {a j} (cert : Derives r k initial a j) :
    ∀ x ∈ sites r S j, Active G r A (F.site (a,x)) := by
  classical
  induction cert with
  | start a =>
    intro x hx
    by_cases h : initial a < r
    · exact Hypercube.eventually_seed (placed a x (by simpa [sites,h] using hx))
    · have hr : initial a = r := by have := bounded a; omega
      apply fill F a (S (initial a)) (initial a) (fun y hy => Hypercube.eventually_seed (placed a y hy))
        (perc _ (bounded a)) ∅ (by simp [Support]) (by simp [hr]) x
  | @lower a i j h _ ih =>
    intro x hx
    apply ih
    by_cases hi : i < r
    · have hj : j < r := lt_of_le_of_lt h hi
      simpa [sites,hi] using nested j i h hi (by simpa [sites,hj] using hx : x ∈ S j)
    · simp [sites,hi]
  | @fill a j B _ hc hn _ ih hBs =>
    intro x _
    by_cases hj : j < r
    · apply fill F a (S j) j (by simpa [sites,hj] using ih) (perc _ (by omega)) B _ hc x
      intro b hb
      exact ⟨hn b hb,fun y => hBs b hb y (by simp [sites])⟩
    · exact ih x (by simp [sites,hj])
  | @raise a j B _ hc hn _ hBs =>
    intro x hx
    exact copy F a x B hc (fun b hb => ⟨hn b hb,hBs b hb x hx⟩)
noncomputable def addressEquiv (k : ℕ) : Fin (2^k) ≃ Cube k :=
  Equiv.ofBijective (fun x => Hypercube.bits k x.val)
    ⟨fun a b h => Fin.ext (Hypercube.bits_inj a.isLt b.isLt h), Hypercube.bits_surj k⟩

noncomputable def addressCode (a : Cube k) : ℕ := ((addressEquiv k).symm a).val

private theorem code_bits {x : ℕ} (h : x < 2^k) : addressCode (Hypercube.bits k x) = x := by
  exact congrArg Fin.val ((addressEquiv k).symm_apply_apply ⟨x,h⟩)

private def dirs (k x : ℕ) (p : ℕ → Bool) :=
  (List.range k).filter (fun i => p (Hypercube.Marked.flip x i))

private theorem witness {x : ℕ} (hx : x < 2^k) (p : ℕ → Bool) :
    ∃ B : Finset (Cube k), B.card = (dirs k x p).length ∧
    ∀ b ∈ B, (hypercube k).Adj (Hypercube.bits k x) b ∧
      ∃ y < 2^k, b = Hypercube.bits k y ∧ p y = true := by
  classical
  let f (i : ℕ) := Hypercube.bits k (x ^^^ 2^i)
  let L := dirs k x p
  have prop {i : ℕ} (h : i ∈ L) : i < k ∧ p (x ^^^ 2^i) = true := by
    obtain ⟨hi,hp⟩ := List.mem_filter.mp h
    exact ⟨List.mem_range.mp hi,by simpa [Hypercube.Marked.flip_eq] using hp⟩
  have bound {i : ℕ} (hi : i < k) : x ^^^ 2^i < 2^k :=
    Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hi)
  refine ⟨L.toFinset.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup]
    · exact List.nodup_range.filter _
    · intro i hi j hj he
      have eq := Hypercube.bits_inj (bound (prop (List.mem_toFinset.mp hi)).1)
        (bound (prop (List.mem_toFinset.mp hj)).1) he
      have h := congrArg (fun z => x ^^^ z) eq
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hlt,hp⟩ := prop (List.mem_toFinset.mp hi)
    exact ⟨Hypercube.bits_flip_adj k x i hlt,_,bound hlt,rfl,hp⟩

private def verifyLabel (r k : ℕ) (start : ℕ → ℕ) (rank : ℕ → ℕ → ℕ)
    (x j : ℕ) : Bool :=
  if j ≤ start x then true else
    let time := rank x j
    let full := (dirs k x (fun y => decide (rank y r < time))).length
    let needed := r-full
    decide (rank x needed < time) ||
      decide (r ≤ (dirs k x (fun y => decide (rank y j < time))).length)

private theorem verify_sound (r : ℕ) (start : ℕ → ℕ) (rank : ℕ → ℕ → ℕ)
    (valid : ∀ x < 2^k, ∀ j ≤ r, verifyLabel r k start rank x j = true) :
    ∀ a : Cube k, Derives r k (start ∘ addressCode) a r := by
  let D := Derives r k (start ∘ addressCode)
  have go (time : ℕ) : ∀ x < 2^k, ∀ j ≤ r, rank x j = time → D (Hypercube.bits k x) j := by
    induction time using Nat.strong_induction_on with
    | h time ih =>
      intro x hx j hj ht
      by_cases base : j ≤ start x
      · apply Derives.lower _ (Derives.start _)
        simpa [Function.comp_def,code_bits hx] using base
      have hv := valid x hx j hj
      simp only [verifyLabel,if_neg base, Bool.or_eq_true,decide_eq_true_eq] at hv
      let p (y : ℕ) := decide (rank y r < rank x j)
      obtain ⟨B,hc,hB⟩ := witness hx p
      have earlier : ∀ b ∈ B, D b r := by
        intro b hb
        obtain ⟨y,hy,rfl,hp⟩ := (hB b hb).2
        exact ih _ (ht ▸ of_decide_eq_true hp) y hy r (by omega) rfl
      rcases hv with fillNow | raiseNow
      · have hk : r - B.card ≤ r := Nat.sub_le _ _
        have hh : rank x (r - B.card) < time := by simpa [hc,p,← ht] using fillNow
        exact Derives.lower hj (Derives.fill B (ih _ hh x hx _ hk rfl)
          (by omega) (fun b hb => (hB b hb).1) earlier)
      · obtain ⟨C,hcard,hC⟩ := witness hx (fun y => decide (rank y j < rank x j))
        cases j with
        | zero => omega
        | succ j =>
          apply Derives.raise C (by omega) (by rwa [hcard]) (fun b hb => (hC b hb).1)
          intro b hb
          obtain ⟨y,hy,rfl,hr⟩ := (hC b hb).2
          exact ih _ (ht ▸ of_decide_eq_true hr) y hy _ hj rfl
  intro a
  obtain ⟨x,hx⟩ := Hypercube.bits_surj k a
  exact hx ▸ go _ x x.isLt r (by omega) rfl

private def checkedRow (r k : ℕ) (start : ℕ → ℕ)
    (rank : ℕ → ℕ → ℕ) (x : ℕ) :=
  (List.range (r+1)).all (verifyLabel r k start rank x)

private theorem checked_sound (r k : ℕ) (start : ℕ → ℕ)
    (rank : ℕ → ℕ → ℕ)
    (h : Hypercube.Marked.checkBlock (checkedRow r k start rank) k 0 = true) :
    ∀ a : Cube k, Derives r k (start ∘ addressCode) a r := by
  apply verify_sound r start rank
  intro x hx j hj
  have hr := Hypercube.Marked.block_sound h x (Nat.zero_le _) (by simpa using hx)
  exact List.all_eq_true.mp hr j (List.mem_range.mpr (by omega))


/-- Address zero carries the old threshold-two family. The three pair addresses
carry the single seed for the threshold-two construction. -/
private def label : ℕ → ℕ → ℕ
  | 1, x => if x = 0 then 1 else 0
  | 2, x => if x = 0 then 2 else if [3,12,48].contains x then 1 else 0
  | 3, x => if x = 3 then 3 else if [0,48,40,5].contains x then 2
    else if [12,26,62,45,59].contains x then 1 else 0
  | _, _ => 0

private def time1 (x : ℕ) : ℕ → ℕ
  | 1 => (0x6050504050404030504040304030302050404030403030204030302030202010504040304030302040303020302020104030302030202010302020102010100 >>> (8*x)) % 256
  | _ => 0
private theorem cert1 : ∀ a : Cube 6, Derives 1 6 (label 1 ∘ addressCode) a 1 :=
  checked_sound 1 6 (label 1) time1 (by decide)

private def time2 (x : ℕ) : ℕ → ℕ
  | 1 => (0x6050504050404030504040304030300050404030403030204030302030202010504040304030302040303020302020104030300030202010302020100010100 >>> (8*x)) % 256
  | 2 => (0x7060605060505040605050405040403060505040504040305040403040303020605050405040403050404030403030205040403040303020403030203020200 >>> (8*x)) % 256
  | _ => 0
private theorem cert2 : ∀ a : Cube 6, Derives 2 6 (label 2 ∘ addressCode) a 2 :=
  checked_sound 2 6 (label 2) time2 (by decide)

private def time3 (x : ℕ) : ℕ → ℕ
  | 1 => (0x600050300010402090a060408090500090a0001080903000a0b0302090a0401070506040600050308090705070806040809010007080201090a000100090100 >>> (8*x)) % 256
  | 2 => (0xb0c08070a0b07060a0b0706090a06000a0b0706090a06000b0c06050a0b05010a0b0908090a0807090a080708090706090a0807080907060a0b0004000a0100 >>> (8*x)) % 256
  | 3 => (0xb0c08070a0b07060a0b0706090a06050a0b0706090a06050b0c06050a0b05040a0b0908090a0807090a080708090706090a0807080907060a0b0304000a0203 >>> (8*x)) % 256
  | _ => 0
private theorem cert3 : ∀ a : Cube 6, Derives 3 6 (label 3 ∘ addressCode) a 3 :=
  checked_sound 3 6 (label 3) time3 (by decide)

private theorem label_bounds : ∀ i j : Fin 4, ∀ a : Fin 64,
    i ≤ j → label i a ≤ label j a ∧ label j a ≤ j := by decide

private noncomputable def point (S : ℕ → Set (Cube t)) (r : ℕ)
    (p : (a : Fin 64) × S (label r a.val)) : Cube (6+t) :=
  Fin.append (addressEquiv 6 p.1) p.2.val
private def layout (S : ℕ → Set (Cube t)) (r : ℕ) := Set.range (point S r)

private theorem layout_count (S : ℕ → Set (Cube t)) (r : ℕ) :
    (layout S r).ncard = ∑ a : Fin 64, (S (label r a.val)).ncard := by
  classical
  have hinj : Function.Injective (point S r) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he := appendInj h
    obtain rfl := (addressEquiv 6).injective he.1
    have : x = y := Subtype.ext he.2
    cases this; rfl
  rw [layout, Set.ncard_range_of_injective hinj,Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Set.fintypeCard_eq_ncard]

private def multiplicity (r j : ℕ) := (Finset.univ.filter (fun a : Fin 64 => label r a = j)).card
private theorem cost (S : ℕ → Set (Cube t)) {r : ℕ} (hr : r ≤ 3) :
    (layout S r).ncard = ∑ j ∈ Finset.range 4, multiplicity r j * (S j).ncard := by
  rw [layout_count]
  let lab (a : Fin 64) := label r a.val
  have hm : ∀ a ∈ (Finset.univ : Finset (Fin 64)), lab a ∈ Finset.range 4 := by
    intro a _
    have hb := (label_bounds ⟨r,by omega⟩ ⟨r,by omega⟩ a le_rfl).2
    change label r a ≤ r at hb
    exact Finset.mem_range.mpr (by change label r a < 4; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_const_nat
  intro a ha
  have he := (Finset.mem_filter.mp ha).2
  change label r a.val = j at he
  rw [he]

private theorem layout_fills (S : ℕ → Set (Cube t)) {r : ℕ} (hr : r ≤ 3)
    (nested : ∀ i j, i ≤ j → j ≤ 3 → S i ⊆ S j)
    (perc : ∀ j ≤ 3, Percolates (hypercube t) j (S j))
    (cert : ∀ a : Cube 6, Derives r 6 (label r ∘ addressCode) a r) :
    Percolates (hypercube (6+t)) r (layout S r) := by
  intro v
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 6 t).surjective v
  apply label_sound (frame t) S (fun i j hij hj => nested i j hij (by omega))
    (fun j hj => perc j (by omega)) (label r ∘ addressCode) _ _ (cert a) x (by simp [sites])
  · intro b
    exact (label_bounds ⟨r,by omega⟩ ⟨r,by omega⟩ ((addressEquiv 6).symm b) le_rfl).2
  · intro b y hy
    exact ⟨⟨(addressEquiv 6).symm b,⟨y,hy⟩⟩, by simp [point,frame,Fin.appendEquiv]⟩

structure Family (t : ℕ) where
  S : ℕ → Set (Cube t)
  zero : S 0 = ∅
  nested : ∀ i j, i ≤ j → j ≤ 3 → S i ⊆ S j
  percolates : ∀ j ≤ 3, Percolates (hypercube t) j (S j)
  one : (S 1).ncard = 1
  two : (S 2).ncard = 1+t/2
  three : (S 3).ncard = 1+t*(t+3)/6

private theorem zero_fills {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) : Percolates G 0 S :=
  fun _ => ⟨1, Or.inr (Nat.zero_le _)⟩

/-- The empty cube has one vertex. -/
def base : Family 0 where
  S j := if j = 0 then ∅ else Set.univ
  zero := by simp
  nested i j hij _ := by by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all
  percolates j _ := by
    by_cases hj : j = 0
    · subst j; exact zero_fills _ _
    · intro v; exact ⟨0, by simp [infectIter,hj]⟩
  one := by simp [Cube]
  two := by simp [Cube]
  three := by simp [Cube]

private theorem multiplicities_one : multiplicity 1 1 = 1 ∧ multiplicity 1 2 = 0 ∧ multiplicity 1 3 = 0 := by decide
private theorem multiplicities_two : multiplicity 2 1 = 3 ∧ multiplicity 2 2 = 1 ∧ multiplicity 2 3 = 0 := by decide
private theorem multiplicities_three : multiplicity 3 1 = 5 ∧ multiplicity 3 2 = 4 ∧ multiplicity 3 3 = 1 := by decide

/-- Add six coordinates, preserving nesting, percolation and the exact costs. -/
noncomputable def step (q : ℕ) (D : Family (6*q)) : Family (6+6*q) where
  S := layout D.S
  zero := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨a,x,hx⟩,rfl⟩
    change x ∈ D.S 0 at hx
    simp [D.zero] at hx
  nested i j hij hj := by
    rintro _ ⟨⟨a,x,hx⟩,rfl⟩
    have h := label_bounds ⟨i,by omega⟩ ⟨j,by omega⟩ a hij
    exact ⟨⟨a,⟨x,D.nested _ _ h.1 (by exact h.2.trans hj) hx⟩⟩,rfl⟩
  percolates j hj := by
    interval_cases j
    · exact zero_fills _ _
    · exact layout_fills D.S (by decide) D.nested D.percolates cert1
    · exact layout_fills D.S (by decide) D.nested D.percolates cert2
    · exact layout_fills D.S (by decide) D.nested D.percolates cert3
  one := by
    obtain ⟨h1,h2,h3⟩ := multiplicities_one
    simp [cost D.S (r:=1) (by decide), Finset.sum_range_succ,D.zero,D.one,h1,h2,h3]
  two := by
    obtain ⟨h1,h2,h3⟩ := multiplicities_two
    simp [cost D.S (r:=2) (by decide), Finset.sum_range_succ,D.zero,D.one,D.two,h1,h2,h3]; omega
  three := by
    obtain ⟨h1,h2,h3⟩ := multiplicities_three
    simp [cost D.S (r:=3) (by decide), Finset.sum_range_succ,D.zero,D.one,D.two,D.three,h1,h2,h3]
    ring_nf
    omega

/-- Nested sets at all three thresholds on every cube of dimension `6*q`. -/
noncomputable def family (q : ℕ) : Family (6*q) := by
  induction q with
  | zero => exact base
  | succ q ih => simpa [Nat.mul_succ,Nat.add_comm] using step q ih

end Hypercube.Nested

