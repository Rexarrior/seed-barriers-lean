import Hypercube.Nested
import Hypercube.FibreGeometry

/-! The centred six-coordinate address templates of the radius-eight construction. -/
namespace Hypercube.EvenNested
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Nested (Cube Family Frame addressEquiv addressCode Derives sites label_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k t : ℕ}

private def frame (t : ℕ) : Frame 6 t (hypercube (6+t)) where
  site := (Fin.appendEquiv 6 t).toEmbedding
  across h := Fibres.appendAcross _ h
  within h := Fibres.appendWithin _ h

private theorem code_bits {x : ℕ} (h : x < 2^k) : addressCode (Hypercube.bits k x) = x :=
  congrArg Fin.val ((addressEquiv k).symm_apply_apply ⟨x,h⟩)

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


/-- Address zero carries the same threshold at every level. -/
def label : ℕ → ℕ → ℕ
  | 1, x => if x = 0 then 1 else 0
  | 2, x => if x = 0 then 2 else if [3,12,48].contains x then 1 else 0
  | 3, x => if x = 0 then 3 else if [33,20,12,3].contains x then 2
    else if [26,51,48,15,46].contains x then 1 else 0
  | _, _ => 0

private def time1 (x : ℕ) : ℕ → ℕ
  | 1 => (0x6050504050404030504040304030302050404030403030204030302030202010504040304030302040303020302020104030302030202010302020102010100 >>> (8*x)) % 256
  | _ => 0
private theorem cert1 : ∀ a : Cube 6, Derives 1 6 (label 1 ∘ addressCode) a 1 :=
  checked_sound 1 6 (label 1) time1 (by decide +kernel)

private def time2 (x : ℕ) : ℕ → ℕ
  | 1 => (0x6050504050404030504040304030300050404030403030204030302030202010504040304030302040303020302020104030300030202010302020100010100 >>> (8*x)) % 256
  | 2 => (0x7060605060505040605050405040403060505040504040305040403040303020605050405040403050404030403030205040403040303020403030203020200 >>> (8*x)) % 256
  | _ => 0
private theorem cert2 : ∀ a : Cube 6, Derives 2 6 (label 2 ∘ addressCode) a 2 :=
  checked_sound 2 6 (label 2) time2 (by decide +kernel)

private def time3 (x : ℕ) : ℕ → ℕ
  | 1 => (0xa090b0a09080a0909080a090005010009000a0908070908080709080106000109080a0908000908080709000304020100010900070608070706080100050100 >>> (8*x)) % 256
  | 2 => (0xb0a0c0b0c0b0b0a0a090b0a080807060a090b0a0b0a0a0909080a09050700050a090b0a0b0a0a0909080a000707060509080a000a0909080807090200060200 >>> (8*x)) % 256
  | 3 => (0xb0a0c0b0c0b0b0a0a090b0a080807060a090b0a0b0a0a0909080a09050704050a090b0a0b0a0a0909080a040707060509080a040a0909080807090304060300 >>> (8*x)) % 256
  | _ => 0
private theorem cert3 : ∀ a : Cube 6, Derives 3 6 (label 3 ∘ addressCode) a 3 :=
  checked_sound 3 6 (label 3) time3 (by decide +kernel)

theorem label_bounds : ∀ i j : Fin 4, ∀ a : Fin 64,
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
    have he := Fibres.appendInj h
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

private theorem zero_fills {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) : Percolates G 0 S :=
  fun _ => ⟨1, Or.inr (Nat.zero_le _)⟩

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


theorem step_mem {q : ℕ} (D : Family (6*q)) (r : ℕ)
    (a : Cube 6) (x : Cube (6*q)) :
    Fin.append a x ∈ (step q D).S r ↔ x ∈ D.S (label r (addressCode a)) := by
  constructor
  · rintro ⟨⟨b,y,hy⟩,he⟩
    obtain ⟨hb,hx⟩ := Fibres.appendInj he
    change addressEquiv 6 b = a at hb
    change y = x at hx
    subst a; subst x
    simpa [addressCode] using hy
  · intro hx
    exact ⟨⟨(addressEquiv 6).symm a,x,hx⟩,by simp [point]⟩

end Hypercube.EvenNested
