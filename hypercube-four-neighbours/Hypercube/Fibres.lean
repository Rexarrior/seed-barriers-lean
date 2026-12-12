import Hypercube.Dynamics
import Hypercube.MarkedCore
import Hypercube.FibreGeometry

/-! Lifting label deductions to the synchronous bootstrap process. -/
namespace Hypercube.Fibres
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

abbrev Cube (d : ℕ) := Fin d → Bool
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}

abbrev Eventually (G : SimpleGraph V) (A : Set V) (v : V) : Prop :=
  v ∈ Hypercube.Eventually G 4 A

private theorem seed {v : V} (h : v ∈ A) : Eventually G A v := Hypercube.eventually_seed h

private theorem spread {v : V} (N : Finset V) (hn : 4 ≤ N.card)
    (h : ∀ w ∈ N, G.Adj v w ∧ Eventually G A w) : Eventually G A v :=
  Hypercube.eventually_spread N hn h

/-- A face decomposed into an address cube and a suffix cube. -/
structure Frame (k t : ℕ) (G : SimpleGraph V) where
  site : Cube k × Cube t ↪ V
  across : ∀ {a b x}, (hypercube k).Adj a b → G.Adj (site (a,x)) (site (b,x))
  within : ∀ {a x y}, (hypercube t).Adj x y → G.Adj (site (a,x)) (site (a,y))

variable {k t : ℕ} (F : Frame k t G)
abbrev Full (a : Cube k) := ∀ x, Eventually G A (F.site (a,x))

def Support (a : Cube k) (B : Finset (Cube k)) : Prop :=
  ∀ b ∈ B, (hypercube k).Adj a b ∧ Full (A := A) F b

private theorem combine (a : Cube k) (x : Cube t) (B : Finset (Cube k))
    (hB : Support (A := A) F a B) (D : Finset (Cube t))
    (hD : ∀ y ∈ D, (hypercube t).Adj x y ∧ Eventually G A (F.site (a,y)))
    (hc : 4 ≤ B.card + D.card) : Eventually G A (F.site (a,x)) := by
  classical
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ h => congrArg Prod.fst (F.site.injective h)⟩
  let g : Cube t ↪ V := ⟨fun y => F.site (a,y), fun _ _ h => congrArg Prod.snd (F.site.injective h)⟩
  have hd : Disjoint (B.map f) (D.map g) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨y,_,he⟩ := Finset.mem_map.mp hw'
    exact (hB b hb).1.ne (congrArg Prod.fst (F.site.injective he))
  apply spread (B.map f ∪ D.map g)
  · simpa [Finset.card_union_of_disjoint hd] using hc
  · intro w hw
    rcases Finset.mem_union.mp hw with hb | hy
    · obtain ⟨b,hin,rfl⟩ := Finset.mem_map.mp hb
      exact ⟨F.across (hB b hin).1, (hB b hin).2 x⟩
    · obtain ⟨y,hin,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨F.within (hD y hin).1,(hD y hin).2⟩

/-- Full external neighbours lower the effective threshold in a fibre. -/
theorem fill (a : Cube k) (S : Set (Cube t)) (j : ℕ)
    (hs : ∀ x ∈ S, Eventually G A (F.site (a,x))) (hp : Percolates (hypercube t) j S)
    (B : Finset (Cube k)) (hB : Support (A := A) F a B) (hc : 4 ≤ B.card + j) :
    Full (A := A) F a := by
  classical
  have lift (n : ℕ) : ∀ x ∈ infectIter (hypercube t) j S n, Eventually G A (F.site (a,x)) := by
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

/-- Four higher-labelled neighbours supply every site of the next seed set. -/
theorem copy (a : Cube k) (x : Cube t) (B : Finset (Cube k)) (hc : 4 ≤ B.card)
    (h : ∀ b ∈ B, (hypercube k).Adj a b ∧ Eventually G A (F.site (b,x))) :
    Eventually G A (F.site (a,x)) := by
  let f : Cube k ↪ V := ⟨fun b => F.site (b,x), fun _ _ e => congrArg Prod.fst (F.site.injective e)⟩
  apply spread (B.map f) (by simpa using hc)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
  exact ⟨F.across (h b hb).1,(h b hb).2⟩

private theorem diffAdj {d} {u v : Cube d} (h : DiffOne u v) : (hypercube d).Adj u v := by
  obtain ⟨i,hi,hh⟩ := h
  exact ⟨fun e => hi (congrFun e i), Or.inl ⟨i,hi,hh⟩⟩

theorem cube_induction {d} (P : Cube d → Prop) (s : Cube d) (hs : P s)
    (step : ∀ u v, (hypercube d).Adj v u → P u → P v) (x : Cube d) : P x := by
  classical
  let patch (B : Finset (Fin d)) (i : Fin d) := if i ∈ B then x i else s i
  have aux (B : Finset (Fin d)) : P (patch B) := by
    induction B using Finset.induction_on with
    | empty => simpa [patch] using hs
    | @insert i B hi ih =>
      by_cases he : x i = s i
      · convert ih using 1
        funext j
        by_cases hj : j = i
        · subst j; simp [patch,he,hi]
        · simp [patch,hj]
      · apply step _ _ (diffAdj ⟨i,by simpa [patch,hi] using he,?_⟩) ih
        intro j hj
        simp [patch,hj]
  simpa [patch] using aux Finset.univ

/-- A helper projects to an arbitrary suffix and lies outside the face. -/
def Helper (a : Cube k) : Prop :=
  ∃ x w, G.Adj (F.site (a,x)) w ∧ Eventually G A w ∧ ∀ p, w ≠ F.site p

theorem helper_fill (a : Cube k) (B : Finset (Cube k)) (hB : Support (A := A) F a B)
    (hc : 3 ≤ B.card) (help : Helper (A := A) F a) : Full (A := A) F a := by
  classical
  obtain ⟨s,w,hw,ha,ho⟩ := help
  let f : Cube k ↪ V := ⟨fun b => F.site (b,s), fun _ _ e => congrArg Prod.fst (F.site.injective e)⟩
  have hnot : w ∉ B.map f := by
    intro h
    obtain ⟨b,_,he⟩ := Finset.mem_map.mp h
    exact ho (b,s) he.symm
  have start : Eventually G A (F.site (a,s)) := by
    apply spread (insert w (B.map f))
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_map]; omega
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨hw,ha⟩
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
        exact ⟨F.across (hB b hb).1,(hB b hb).2 s⟩
  intro x
  apply cube_induction (fun y => Eventually G A (F.site (a,y))) s start _ x
  intro u v hadj hu
  apply combine F a v B hB {u}
  · simpa using And.intro hadj hu
  · simp; omega

/-- A label is a lower bound. Four denotes a full fibre. -/
inductive Derives (k : ℕ) (initial : Cube k → ℕ) (helpers : Cube k → Prop) :
    Cube k → ℕ → Prop
  | start (a) : Derives k initial helpers a (initial a)
  | lower {a i j} : j ≤ i → Derives k initial helpers a i → Derives k initial helpers a j
  | fill {a j} (B : Finset (Cube k)) : Derives k initial helpers a j → 4 ≤ B.card + j →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives k initial helpers b 4) →
      Derives k initial helpers a 4
  | raise {a j} (B : Finset (Cube k)) : j < 4 → 4 ≤ B.card →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives k initial helpers b (j+1)) →
      Derives k initial helpers a (j+1)
  | help {a} (B : Finset (Cube k)) : helpers a → 3 ≤ B.card →
      (∀ b ∈ B, (hypercube k).Adj a b) → (∀ b ∈ B, Derives k initial helpers b 4) →
      Derives k initial helpers a 4

def sites (S : ℕ → Set (Cube t)) (j : ℕ) : Set (Cube t) :=
  if j < 4 then S j else Set.univ

theorem label_sound (S : ℕ → Set (Cube t))
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ 4)
    (placed : ∀ a x, x ∈ S (initial a) → F.site (a,x) ∈ A)
    (helpers : Cube k → Prop) (external : ∀ a, helpers a → Helper (A := A) F a)
    {a j} (cert : Derives k initial helpers a j) :
    ∀ x ∈ sites S j, Eventually G A (F.site (a,x)) := by
  classical
  induction cert with
  | start a =>
    intro x hx
    by_cases h : initial a < 4
    · exact seed (placed a x (by simpa [sites,h] using hx))
    · have h4 : initial a = 4 := by have := bounded a; omega
      apply fill F a (S (initial a)) (initial a) (fun y hy => seed (placed a y hy))
        (perc _ (bounded a)) ∅ (by simp [Support]) (by simp [h4]) x
  | @lower a i j h _ ih =>
    intro x hx
    apply ih
    by_cases hi : i < 4
    · have hj : j < 4 := lt_of_le_of_lt h hi
      simpa [sites,hi] using nested j i h hi (by simpa [sites,hj] using hx : x ∈ S j)
    · simp [sites,hi]
  | @fill a j B _ hc hn _ ih hBs =>
    intro x _
    by_cases hj : j < 4
    · apply fill F a (S j) j (by simpa [sites,hj] using ih) (perc _ (by omega)) B _ hc x
      intro b hb
      exact ⟨hn b hb,fun y => hBs b hb y (by simp [sites])⟩
    · exact ih x (by simp [sites,hj])
  | @raise a j B _ hc hn _ hBs =>
    intro x hx
    exact copy F a x B hc (fun b hb => ⟨hn b hb,hBs b hb x hx⟩)
  | @help a B hh hc hn _ hBs =>
    intro x _
    exact helper_fill F a B (fun b hb => ⟨hn b hb,fun y => hBs b hb y (by simp [sites])⟩)
      hc (external a hh) x

def puncture (initial : Cube k → ℕ) (root : Cube k) (a : Cube k) : ℕ :=
  if a = root then 0 else initial a

/-- Deleting the sole seed in a level-one root leaves the label-zero seed set
empty there. The helpers may have unrelated suffixes. -/
theorem punctured_face (S : ℕ → Set (Cube t)) (empty : S 0 = ∅)
    (nested : ∀ i j, i ≤ j → j < 4 → S i ⊆ S j)
    (perc : ∀ j ≤ 4, Percolates (hypercube t) j (S j))
    (initial : Cube k → ℕ) (bounded : ∀ a, initial a ≤ 4) (root : Cube k)
    (placed : ∀ a ≠ root, ∀ x ∈ S (initial a), F.site (a,x) ∈ A)
    (helpers : Cube k → Prop) (external : ∀ a, helpers a → Helper (A := A) F a)
    (cert : ∀ a, Derives k (puncture initial root) helpers a 4) :
    ∀ a, Full (A := A) F a := by
  intro a x
  apply label_sound F S nested perc (puncture initial root) _ _ helpers external (cert a) x
  · simp [sites]
  · intro b
    by_cases h : b = root <;> simp [puncture,h,bounded]
  · intro b y hy
    by_cases h : b = root
    · simp [puncture,h,empty] at hy
    · exact placed b h y (by simpa [puncture,h] using hy)

/-- The face at fixed outer bits in the actual hypercube of the problem. -/
def cubeFrame {o : ℕ} (z : Cube o) (k t : ℕ) : Frame k t (hypercube (o+(k+t))) where
  site := ⟨fun p => Fin.append z (Fin.append p.1 p.2),fun _ _ h =>
    Prod.ext (appendInj (appendInj h).2).1 (appendInj (appendInj h).2).2⟩
  across h := appendWithin _ (appendAcross _ h)
  within h := appendWithin _ (appendWithin _ h)

/-- A single infected seed one outer-coordinate flip from the face is a helper. -/
theorem outer_helper {o : ℕ} {z z' : Cube o} (hz : (hypercube o).Adj z z')
    (a : Cube k) (s : Cube t) {A : Set (Cube (o+(k+t)))}
    (hs : Fin.append z' (Fin.append a s) ∈ A) :
    Helper (A := A) (cubeFrame z k t) a := by
  refine ⟨s,_,appendAcross _ hz,seed hs,fun p he => ?_⟩
  exact hz.ne (appendInj he).1.symm

/-- The placed seed set, before adding any outer helpers. -/
def layout (S : ℕ → Set (Cube t)) (initial : Cube k → ℕ) : Set V :=
  {v | ∃ a x, x ∈ S (initial a) ∧ v = F.site (a,x)}

omit [Fintype V] in
theorem puncture_layout (S : ℕ → Set (Cube t)) (empty : S 0 = ∅)
    (s : Cube t) (single : S 1 = {s}) (initial : Cube k → ℕ)
    (r : Cube k) (one : initial r = 1) :
    layout F S (puncture initial r) = layout F S initial \ {F.site (r,s)} := by
  ext v
  constructor
  · rintro ⟨a,x,hx,rfl⟩
    by_cases h : a = r
    · simp [puncture,h,empty] at hx
    · refine ⟨⟨a,x,by simpa [puncture,h] using hx,rfl⟩,?_⟩
      intro he
      exact h (congrArg Prod.fst (F.site.injective he))
  · rintro ⟨⟨a,x,hx,rfl⟩,ne⟩
    by_cases h : a = r
    · subst a
      have e : x = s := by simpa [one,single] using hx
      exact False.elim (ne (by simp [e]))
    · exact ⟨a,x,by simpa [puncture,h] using hx,rfl⟩

theorem layout_cost (S : ℕ → Set (Cube t)) (initial : Cube k → ℕ) :
    (layout F S initial).ncard = ∑ a, (S (initial a)).ncard := by
  classical
  let f : (Σ a, ↥(S (initial a))) → ↥(layout F S initial) := fun p =>
    ⟨F.site (p.1,p.2.val),p.1,p.2.val,p.2.property,rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have hab := F.site.injective (congrArg Subtype.val he)
    have h₁ := congrArg Prod.fst hab
    dsimp at h₁
    subst b
    have h₂ : x = y := Subtype.ext (congrArg Prod.snd hab)
    cases h₂
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨v,a,x,hx,rfl⟩
    exact ⟨⟨a,⟨x,hx⟩⟩,rfl⟩
  simpa only [Fintype.card_sigma, Set.fintypeCard_eq_ncard] using
    (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).symm

theorem puncture_cost (S : ℕ → Set (Cube t)) (empty : S 0 = ∅)
    (s : Cube t) (single : S 1 = {s}) (initial : Cube k → ℕ)
    (r : Cube k) (one : initial r = 1) :
    (layout F S (puncture initial r)).ncard + 1 = (layout F S initial).ncard := by
  rw [puncture_layout F S empty s single initial r one]
  exact Set.ncard_sdiff_singleton_add_one ⟨r,s,by simp [one,single],rfl⟩ (Set.toFinite _)

/-! Finite certificate verifier. A byte records the first round in which a
site reaches a given level. Only strict earlier-round dependencies are used. -/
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

private def verifyLabel (k : ℕ) (start : ℕ → ℕ) (helper : ℕ → Bool) (rank : ℕ → ℕ → ℕ)
    (x j : ℕ) : Bool :=
  if j ≤ start x then true else
    let time := rank x j
    let full := (dirs k x (fun y => decide (rank y 4 < time))).length
    let needed := 4-full
    decide (rank x needed < time) ||
      (helper x && decide (3 ≤ full)) ||
      decide (4 ≤ (dirs k x (fun y => decide (rank y j < time))).length)

private theorem verify_sound (start : ℕ → ℕ) (helper : ℕ → Bool) (rank : ℕ → ℕ → ℕ)
    (valid : ∀ x < 2^k, ∀ j ≤ 4, verifyLabel k start helper rank x j = true) :
    ∀ a : Cube k, Derives k (start ∘ addressCode) (fun b => helper (addressCode b)) a 4 := by
  let D := Derives k (start ∘ addressCode) (fun b => helper (addressCode b))
  have go (time : ℕ) : ∀ x < 2^k, ∀ j ≤ 4, rank x j = time → D (Hypercube.bits k x) j := by
    induction time using Nat.strong_induction_on with
    | h time ih =>
      intro x hx j hj ht
      by_cases base : j ≤ start x
      · apply Derives.lower _ (Derives.start _)
        simpa [Function.comp_def,code_bits hx] using base
      have hv := valid x hx j hj
      simp only [verifyLabel,if_neg base, Bool.or_eq_true, Bool.and_eq_true,decide_eq_true_eq] at hv
      let p (y : ℕ) := decide (rank y 4 < rank x j)
      obtain ⟨B,hc,hB⟩ := witness hx p
      have earlier : ∀ b ∈ B, D b 4 := by
        intro b hb
        obtain ⟨y,hy,rfl,hp⟩ := (hB b hb).2
        exact ih _ (ht ▸ of_decide_eq_true hp) y hy 4 (by decide) rfl
      rcases hv with (fillNow | helpNow) | raiseNow
      · have hk : 4 - B.card ≤ 4 := Nat.sub_le _ _
        have hh : rank x (4 - B.card) < time := by simpa [hc,p,← ht] using fillNow
        exact Derives.lower hj (Derives.fill B (ih _ hh x hx _ hk rfl)
          (by omega) (fun b hb => (hB b hb).1) earlier)
      · exact Derives.lower hj (Derives.help B (by simpa [code_bits hx] using helpNow.1)
          (by simpa [hc,p] using helpNow.2) (fun b hb => (hB b hb).1) earlier)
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
  exact hx ▸ go _ x x.isLt 4 (by decide) rfl

def checkedRow (k : ℕ) (start : ℕ → ℕ) (helper : ℕ → Bool)
    (rank : ℕ → ℕ → ℕ) (x : ℕ) :=
  (List.range 5).all (verifyLabel k start helper rank x)

theorem checked_sound (k : ℕ) (start : ℕ → ℕ) (helper : ℕ → Bool)
    (rank : ℕ → ℕ → ℕ)
    (h : Hypercube.Marked.checkBlock (checkedRow k start helper rank) k 0 = true) :
    ∀ a : Cube k, Derives k (start ∘ addressCode) (fun b => helper (addressCode b)) a 4 := by
  apply verify_sound start helper rank
  intro x hx j hj
  have hr := Hypercube.Marked.block_sound h x (Nat.zero_le _) (by simpa using hx)
  exact List.all_eq_true.mp hr j (List.mem_range.mpr (by omega))

def rawLabel (g₁ g₂ g₃ g₄ : List ℕ) (x : ℕ) : ℕ :=
  if g₄.contains x then 4 else if g₃.contains x then 3
  else if g₂.contains x then 2 else if g₁.contains x then 1 else 0

def deletedLabel (start : ℕ → ℕ) (root x : ℕ) := if x = root then 0 else start x

theorem deleted_eq (start : ℕ → ℕ) (r : Fin (2^k)) :
    deletedLabel start r.val ∘ addressCode = puncture (start ∘ addressCode) ((addressEquiv k) r) := by
  funext a
  have e : addressCode a = r.val ↔ a = (addressEquiv k) r := by
    change ((addressEquiv k).symm a).val = r.val ↔ _
    rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  simp [deletedLabel,puncture,e]


set_option maxHeartbeats 0
set_option maxRecDepth 8192
def initial4 : ℕ → ℕ := rawLabel [3] [0, 5, 9] [10, 12, 15] [6]

def helpers4 (x : ℕ) : Bool := ([2, 1, 7, 11] : List ℕ).contains x

theorem root4_one : initial4 3 = 1 := by decide

private def t4O_1 : Hypercube.Marked.Table :=
  (.leaf 0x10100010000010100000100010100)

private def t4O_2 : Hypercube.Marked.Table :=
  (.leaf 0x20200080000020800000209080800)

private def t4O_3 : Hypercube.Marked.Table :=
  (.leaf 0x30600080007060800070609080807)

private def t4O_4 : Hypercube.Marked.Table :=
  (.leaf 0x5040605080507060800070609080807)

private def time4O (x : ℕ) : ℕ → ℕ
  | 1 => t4O_1.get x
  | 2 => t4O_2.get x
  | 3 => t4O_3.get x
  | 4 => t4O_4.get x
  | _ => 0

private theorem accept4O : Hypercube.Marked.checkBlock (checkedRow 4 initial4 (fun _ => false) time4O) 4 0 = true := by decide +kernel

theorem ordinary4 : ∀ a : Cube 4, Derives 4 (initial4 ∘ addressCode) (fun _ => False) a 4 := by
  simpa using checked_sound _ _ _ _ accept4O

private def t4P_1 : Hypercube.Marked.Table :=
  (.leaf 0x10100080000010800000109080800)

private def t4P_2 : Hypercube.Marked.Table :=
  (.leaf 0x20200080000020800000209080800)

private def t4P_3 : Hypercube.Marked.Table :=
  (.leaf 0x30600080007060800070609080807)

private def t4P_4 : Hypercube.Marked.Table :=
  (.leaf 0x5040605080507060800070609080807)

private def time4P (x : ℕ) : ℕ → ℕ
  | 1 => t4P_1.get x
  | 2 => t4P_2.get x
  | 3 => t4P_3.get x
  | 4 => t4P_4.get x
  | _ => 0

private theorem accept4P : Hypercube.Marked.checkBlock (checkedRow 4 (deletedLabel initial4 3) helpers4 time4P) 4 0 = true := by decide +kernel

theorem punctured4 : ∀ a : Cube 4, Derives 4 (puncture (initial4 ∘ addressCode) ((addressEquiv 4) ⟨3,by decide⟩)) (fun b => helpers4 (addressCode b)) a 4 := by
  rw [← deleted_eq]
  exact checked_sound _ _ _ _ accept4P

def initial8 : ℕ → ℕ := rawLabel [10, 24, 57, 92, 130, 149, 155, 158, 191, 195, 204, 229, 249, 254] [36, 43, 48, 66, 71, 80, 86, 90, 96, 123, 136, 170, 201, 207] [106, 108, 111, 160, 192, 240] [102]

def helpers8 (x : ℕ) : Bool := ([228, 231, 225, 237] : List ℕ).contains x

theorem root8_one : initial8 229 = 1 := by decide

private def t8O_1 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x70006010a0b01000c0d05000b0c000106010300010002010500040100050304) (.leaf 0xa0b090a0b0c000b17181a1916171b1a090a0001000503041a191b001b1a1c1b)) (.fork (.leaf 0x8090708090a02010d0e00070a0d010007080001000101000c0d01060b0c0005) (.leaf 0xc080b060d050c0e191b1a00181c1b08090100050004011b1a1c1b1c1b1d1c))) (.fork (.fork (.leaf 0x171114111600150f1812191217131807181215121713160019131a13181419) (.leaf 0x131612001415131416191b1a15001c1b14171314151614151b1a1c1b1c1b1d1c)) (.fork (.leaf 0xf181013101703000e19111a0018121900190114111806070d1a001b1219131a) (.leaf 0x121711121316000d001a1c1b14191d1c13180013141705001c1b1d1c1d1c1e1d))))

private def t8O_2 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001602160d1400190e17001a1b001a11020800120013021a0019021b1c1a1b) (.leaf 0x2526242524252324262725262526242512100002130f140e1b1a1c001c1d1d1c)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e001d1e1f1d1e0f0e0002000212001c1d1a1c1d1e1c1d) (.leaf 0x24252324232422232526242524252324110f0200120013021d1e1d1d1e1f1e1e))) (.fork (.fork (.leaf 0x2324222322230022242523242324222324252324232422232526242524252324) (.leaf 0x2627252625262425272826272627252625262425242523242627252625262425)) (.fork (.leaf 0x2223212221221f212324222322232122001a0218171916171d1e001d1e1f1d1e) (.leaf 0x2324222322230022242523242324222314190017161814001e1f1e1e1f201f1f))))

private def t8O_3 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001608160d1500190e18001a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x2526242524252324262725262526242512100006130f140e1b1a1c0c1c1d1d1c)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0006110d120c1c1d1b1c1d1e1c1d) (.leaf 0x24252324232422232526242524252324110f0300120e130d1d1e1d1d1e1f1e1e))) (.fork (.fork (.leaf 0x2324222322232122242523242324222324252324232422232526242524252324) (.leaf 0x2627252625262425272826272627252625262425242523242627252625262425)) (.fork (.leaf 0x22232122212220212324222322232122111a0618171916171d1e1c1d1e1f1d1e) (.leaf 0x2324222322232122242523242324222314190017161815161e1f1e1e1f201f1f))))

private def t8O_4 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x170a1609160d150a190e180a1a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x2526242524252324262725262526242512100506130f140e1b1a1c0c1c1d1d1c)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0506110d120c1c1d1b1c1d1e1c1d) (.leaf 0x24252324232422232526242524252324110f0400120e130d1d1e1d1d1e1f1e1e))) (.fork (.fork (.leaf 0x2324222322232122242523242324222324252324232422232526242524252324) (.leaf 0x2627252625262425272826272627252625262425242523242627252625262425)) (.fork (.leaf 0x22232122212220212324222322232122111a0618171916171d1e1c1d1e1f1d1e) (.leaf 0x2324222322232122242523242324222314190517161815161e1f1e1e1f201f1f))))

private def time8O (x : ℕ) : ℕ → ℕ
  | 1 => t8O_1.get x
  | 2 => t8O_2.get x
  | 3 => t8O_3.get x
  | 4 => t8O_4.get x
  | _ => 0

private theorem accept8O : Hypercube.Marked.checkBlock (checkedRow 8 initial8 (fun _ => false) time8O) 8 0 = true := by decide +kernel

theorem ordinary8 : ∀ a : Cube 8, Derives 8 (initial8 ∘ addressCode) (fun _ => False) a 4 := by
  simpa using checked_sound _ _ _ _ accept8O

private def t8P_1 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x70006010a0b01000c0d05000b0c000106010300010002010500040100050304) (.leaf 0xa2609250b2700262a2b2d2c292a2e2d090a0001000503042d2c2e002e2d2f2e)) (.fork (.leaf 0x8090708090a02010d0e00070a0d010007080001000101000c0d01060b0c0005) (.leaf 0x270826062805270e2c2e2d002b2f2e08090100050004012e2d2f2e2f2e302f))) (.fork (.fork (.leaf 0x30112b112f002c0f311232123013310731122c1230132d0032133313311432) (.leaf 0x262f252c272e262d29302e3128002f302730262d282f272e2e312f322f303031)) (.fork (.leaf 0xf31102a103003000e321133003112320032012b113106070d33003412321333) (.leaf 0x12301129132f002800312f32143030311331002a143005002f32303330313132))))

private def t8P_2 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001602160d1400190e17001a1b001a11020800120013021a0019021b1c1a1b) (.leaf 0x25262425242723262f2e2e2d302f2f2e12100002130f140e2e2d2f002f2e302f)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e001d1e1f1d1e0f0e0002000212001c1d1a1c1d1e1c1d) (.leaf 0x2427232623282227302f2f2e3130302f110f0200120013022f2e302f302f3130))) (.fork (.fork (.leaf 0x2331222b2230002c24322333233122322432232c2331222d2533243424322333) (.leaf 0x2630252c272f262d30312f32313230312731262d2830272e2f32303330313132)) (.fork (.leaf 0x2232212a21311f2123332234223221330033022b173216171d3400351e331d34) (.leaf 0x233122292230002831323033323331321432002a163114003033313431323233))))

private def t8P_3 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x17001608160d1500190e18001a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x25262425242723262f2e2e2d302f2f2e12100006130f140e2e2d2f0c2f2e302f)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0006110d120c1c1d1b1c1d1e1c1d) (.leaf 0x2427232623282227302f2f2e3130302f110f0300120e130d2f2e302f302f3130))) (.fork (.fork (.leaf 0x2331222b2230212c24322333233122322432232c2331222d2533243424322333) (.leaf 0x2630252c272f262d30312f32313230312731262d2830272e2f32303330313132)) (.fork (.leaf 0x2232212a2131202123332234223221331133062b173216171d341c351e331d34) (.leaf 0x233122292230212831323033323331321432002a163115163033313431323233))))

private def t8P_4 : Hypercube.Marked.Table :=
  (.fork (.fork (.fork (.leaf 0x170a1609160d150a190e180a1a1b191a110b0807120c130b1a0c190b1b1c1a1b) (.leaf 0x25262425242723262f2e2e2d302f2f2e12100506130f140e2e2d2f0c2f2e302f)) (.fork (.leaf 0x1e1f1d1e1f201e1f1d1e1c1d1e1f1d1e100e0506110d120c1c1d1b1c1d1e1c1d) (.leaf 0x2427232623282227302f2f2e3130302f110f0400120e130d2f2e302f302f3130))) (.fork (.fork (.leaf 0x2331222b2230212c24322333233122322432232c2331222d2533243424322333) (.leaf 0x2630252c272f262d30312f32313230312731262d2830272e2f32303330313132)) (.fork (.leaf 0x2232212a2131202123332234223221331133062b173216171d341c351e331d34) (.leaf 0x233122292230212831323033323331321432052a163115163033313431323233))))

private def time8P (x : ℕ) : ℕ → ℕ
  | 1 => t8P_1.get x
  | 2 => t8P_2.get x
  | 3 => t8P_3.get x
  | 4 => t8P_4.get x
  | _ => 0

private theorem accept8P : Hypercube.Marked.checkBlock (checkedRow 8 (deletedLabel initial8 229) helpers8 time8P) 8 0 = true := by decide +kernel

theorem punctured8 : ∀ a : Cube 8, Derives 8 (puncture (initial8 ∘ addressCode) ((addressEquiv 8) ⟨229,by decide⟩)) (fun b => helpers8 (addressCode b)) a 4 := by
  rw [← deleted_eq]
  exact checked_sound _ _ _ _ accept8P

end Hypercube.Fibres
