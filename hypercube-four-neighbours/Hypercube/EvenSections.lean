import Hypercube.Even
import Hypercube.Alignment
import Hypercube.Encoded
import Hypercube.EvenNested
import Hypercube.SyncTime
import Hypercube.SyncBounds
import Hypercube.PaperLayout12

/-! Centred optimal even-dimensional witnesses and their bounded coordinate sections. -/
namespace Hypercube.EvenSections
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube addressCode)
open Time (dist)
open Alignment (zero)
noncomputable section

/-- Synchronous infection transfers along an adjacency-preserving embedding. -/
theorem iter_image {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ↪ W)
    (adj : ∀ {x y}, G.Adj x y → H.Adj (e x) (e y))
    {A : Set V} {B : Set W} (placed : e '' A ⊆ B) (r n : ℕ) :
    e '' infectIter G r A n ⊆ infectIter H r B n := by
  induction n with
  | zero => exact placed
  | succ n ih =>
    rintro _ ⟨x, hx | hx, rfl⟩
    · exact Or.inl (ih ⟨x, hx, rfl⟩)
    · apply Or.inr
      change r ≤ (G.neighborSet x ∩ infectIter G r A n).ncard at hx
      change r ≤ (H.neighborSet (e x) ∩ infectIter H r B n).ncard
      refine hx.trans ?_
      calc
        _ = (e '' (G.neighborSet x ∩ infectIter G r A n)).ncard :=
          (Set.ncard_image_of_injective _ e.injective).symm
        _ ≤ _ := Set.ncard_le_ncard (by
          rintro _ ⟨y, hy, rfl⟩
          exact ⟨adj hy.1, ih ⟨y, hy.2, rfl⟩⟩) (Set.toFinite _)

private theorem percolates_image {d : ℕ} (e : Cube d ≃ Cube d)
    (adj : ∀ {x y}, (hypercube d).Adj x y → (hypercube d).Adj (e x) (e y))
    {A : Set (Cube d)} {r : ℕ} (hp : Percolates (hypercube d) r A) :
    Percolates (hypercube d) r (e '' A) := by
  intro x
  obtain ⟨v, rfl⟩ := e.surjective x
  obtain ⟨n, hn⟩ := hp v
  exact ⟨n, iter_image e.toEmbedding adj Set.Subset.rfl r n ⟨v, hn, rfl⟩⟩

@[simp] theorem append_zero (k t : ℕ) : Fin.append (zero k) (zero t) = zero (k+t) := by
  ext i
  exact Fin.addCases (fun j => by simp [zero]) (fun j => by simp [zero]) i

theorem dist_append {k t : ℕ} (a b : Cube k) (x y : Cube t) :
    dist (Fin.append a x) (Fin.append b y) = dist a b + dist x y := by
  simp only [Time.dist, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

@[simp] theorem dist_self {d : ℕ} (x : Cube d) : dist x x = 0 := by
  simp [Time.dist]

theorem dist_eq_zero {d : ℕ} {x y : Cube d} : dist x y = 0 ↔ x = y := by
  simp [Time.dist, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]

theorem dist_le_dim {d : ℕ} (x y : Cube d) : dist x y ≤ d := by
  simpa [Time.dist] using Finset.card_filter_le (s := Finset.univ) (p := fun i => x i ≠ y i)

def shift {d : ℕ} (c : Cube d) := Alignment.change (Equiv.refl _) c

@[simp] theorem shift_apply {d : ℕ} (c x : Cube d) (i : Fin d) : shift c x i = xor (x i) (c i) := rfl
@[simp] theorem shift_symm {d : ℕ} (c : Cube d) : (shift c).symm = shift c := by ext x i; rfl
@[simp] theorem shift_zero {d : ℕ} (c : Cube d) : shift c (zero d) = c := by ext i; simp [zero]

theorem dist_shift {d : ℕ} (c x y : Cube d) : dist (shift c x) y = dist x (shift c y) := by
  unfold Time.dist
  have hp (i : Fin d) : (shift c x i ≠ y i) ↔ (x i ≠ shift c y i) := by
    simp only [shift_apply]
    cases x i <;> cases y i <;> cases c i <;> decide
  rw [Finset.filter_congr (fun i _ => hp i)]

private theorem shift_adj {d : ℕ} (c : Cube d) {x y : Cube d}
    (h : (hypercube d).Adj x y) : (hypercube d).Adj (shift c x) (shift c y) :=
  Alignment.change_adj _ _ h

/-- A fibre uses its raw address for the labels and its translated address for the coordinates. -/
def centeredFrame {k : ℕ} (c : Cube k) (t : ℕ) : Fibres.Frame k t (hypercube (k+t)) where
  site := ⟨fun p => Fin.append (shift c p.1) p.2,
    fun _ _ h => Prod.ext ((shift c).injective (Fibres.appendInj h).1) (Fibres.appendInj h).2⟩
  across h := Fibres.appendAcross _ (shift_adj _ h)
  within h := Fibres.appendWithin _ h

private def nestedCode (r : ℕ) (a : Cube 6) : ℕ :=
  EvenNested.label r (Nested.addressCode a)

private theorem nestedCode_zero {r : ℕ} (hr : r ≤ 3) : nestedCode r (zero 6) = r := by
  have he : Nested.addressEquiv 6 (0 : Fin 64) = zero 6 := by ext i; simp [Nested.addressEquiv, bits, zero]
  have hc : Nested.addressCode (zero 6) = 0 := by
    rw [← he]
    exact congrArg Fin.val ((Nested.addressEquiv 6).symm_apply_apply (0 : Fin 64))
  unfold nestedCode
  rw [hc]
  interval_cases r <;> decide

private theorem nestedCode_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 3) (a : Cube 6) :
    nestedCode i a ≤ nestedCode j a ∧ nestedCode j a ≤ j :=
  EvenNested.label_bounds ⟨i,by omega⟩ ⟨j,by omega⟩ ((Nested.addressEquiv 6).symm a) h

set_option maxRecDepth 8192 in
private theorem nestedWeight {r : ℕ} (hr : r ≤ 3) (a : Cube 6)
    (h : 0 < nestedCode r a) : dist a (zero 6) ≤ 2*(r-nestedCode r a) := by
  have check : ∀ r : Fin 4, ∀ b : Fin 64, 0 < EvenNested.label r b →
      dist (bits 6 b.val) (zero 6) ≤ 2*(r.val-EvenNested.label r b) := by decide +kernel
  let b := (Nested.addressEquiv 6).symm a
  have hh := check ⟨r,by omega⟩ b h
  change dist (Nested.addressEquiv 6 b) (zero 6) ≤ 2*(r-nestedCode r a) at hh
  rwa [(Nested.addressEquiv 6).apply_symm_apply a] at hh

private def step6At {t : ℕ} (q : ℕ) (h : t = 6*q) (D : Nested.Family t) :
    Nested.Family (6+t) := by
  subst t
  exact EvenNested.step q D

private def step6 {t : ℕ} (ht : t % 6 = 0) (D : Nested.Family t) : Nested.Family (6+t) :=
  step6At (t/6) (by omega) D

private theorem step6At_mem {t : ℕ} (q : ℕ) (h : t = 6*q) (D : Nested.Family t) (r : ℕ)
    (a : Cube 6) (x : Cube t) :
    Fin.append a x ∈ (step6At q h D).S r ↔ x ∈ D.S (nestedCode r a) := by
  subst t
  exact EvenNested.step_mem D r a x

private theorem step6_mem {t : ℕ} (ht : t % 6 = 0) (D : Nested.Family t) (r : ℕ)
    (a : Cube 6) (x : Cube t) :
    Fin.append a x ∈ (step6 ht D).S r ↔ x ∈ D.S (nestedCode r a) :=
  step6At_mem _ _ D r a x

private theorem step6_radius {t : ℕ} (ht : t % 6 = 0) (D : Nested.Family t)
    (hd : ∀ j ≤ 3, ∀ x ∈ D.S j, dist x (zero t) ≤ 2*(j-1))
    (r : ℕ) (hr : r ≤ 3) (w : Cube (6+t)) (hw : w ∈ (step6 ht D).S r) :
    dist w (zero (6+t)) ≤ 2*(r-1) := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 6 t).surjective w
  have hx := (step6_mem ht D r a x).mp hw
  have hp : 0 < nestedCode r a := by
    by_contra! h
    rw [show nestedCode r a = 0 by omega, D.zero] at hx
    exact hx
  have hl := (nestedCode_mono le_rfl hr a).2
  have ha := nestedWeight hr a hp
  have hh := hd _ (hl.trans hr) x hx
  change dist (Fin.append a x) (zero (6+t)) ≤ _
  rw [← append_zero 6 t, dist_append]
  omega

/-- Dimensions obtained by extending the final block by twelve coordinates at a time. -/
@[reducible] def dim (base : ℕ) : ℕ → ℕ
  | 0 => base
  | n+1 => 12 + dim base n

theorem dim_eq (base n : ℕ) : dim base n = base + 12*n := by
  induction n with
  | zero => simp [dim]
  | succ n ih => simp only [dim, ih]; omega

private theorem dim_mod {base : ℕ} (hb : base = 0 ∨ base = 6) (n : ℕ) : dim base n % 6 = 0 := by
  rw [dim_eq]
  rcases hb with rfl | rfl <;> omega

private def nestedBase (base : ℕ) (hb : base = 0 ∨ base = 6) : Nested.Family base :=
  if h : base = 0 then h.symm ▸ Nested.base
  else (hb.resolve_left h).symm ▸ step6 (t := 0) (by decide) Nested.base

private theorem base_radius (base : ℕ) (hb : base = 0 ∨ base = 6) (r : ℕ) (hr : r ≤ 3)
    (x : Cube base) (hx : x ∈ (nestedBase base hb).S r) : dist x (zero base) ≤ 2*(r-1) := by
  rcases hb with rfl | rfl
  · exact (dist_le_dim _ _).trans (Nat.zero_le _)
  · have hm : x ∈ (step6 (t := 0) (by decide) Nested.base).S r := by
      simpa only [nestedBase, dif_neg (by decide : 6 ≠ 0)] using hx
    exact step6_radius (t := 0) (by decide) Nested.base
      (fun _ _ x _ => (dist_le_dim x _).trans (Nat.zero_le _)) r hr x hm

private def step12 {t : ℕ} (ht : t % 6 = 0) (D : Nested.Family t) : Nested.Family (12+t) :=
  cast (congrArg Nested.Family (Nat.add_assoc 6 6 t).symm)
    (step6 (t := 6+t) (by omega) (step6 ht D))

/-- The suffix family uses two successive six-coordinate steps at every layer. -/
def lower (base : ℕ) (hb : base = 0 ∨ base = 6) : (n : ℕ) → Nested.Family (dim base n)
  | 0 => nestedBase base hb
  | n+1 => step12 (dim_mod hb n) (lower base hb n)

private theorem radius_cast {u v : ℕ} (h : u = v) (D : Nested.Family u)
    (hr : ∀ j ≤ 3, ∀ x ∈ D.S j, dist x (zero u) ≤ 2*(j-1)) :
    ∀ j ≤ 3, ∀ x ∈ (cast (congrArg Nested.Family h) D).S j, dist x (zero v) ≤ 2*(j-1) := by
  subst v
  exact hr

theorem lower_radius {base n : ℕ} (hb : base = 0 ∨ base = 6) :
    ∀ r ≤ 3, ∀ x ∈ (lower base hb n).S r, dist x (zero _) ≤ 2*(r-1) := by
  induction n with
  | zero => exact base_radius base hb
  | succ n ih =>
    exact radius_cast (Nat.add_assoc 6 6 (dim base n)).symm _
      (step6_radius _ _ (step6_radius _ _ ih))

private def split6 (a : Cube 12) : Cube 6 × Cube 6 := (Fin.appendEquiv 6 6).symm a

private theorem mem_cast {u v : ℕ} (h : u = v) (D : Nested.Family u)
    (r : ℕ) (x : Cube v) :
    x ∈ (cast (congrArg Nested.Family h) D).S r ↔ x ∘ Fin.cast h ∈ D.S r := by
  subst v
  rfl

private theorem lower_succ_mem {base n : ℕ} (hb : base = 0 ∨ base = 6)
    (r : ℕ) (a : Cube 12) (x : Cube (dim base n)) :
    Fin.append a x ∈ (lower base hb (n+1)).S r ↔
      x ∈ (lower base hb n).S (nestedCode (nestedCode r (split6 a).1) (split6 a).2) := by
  have hh := dim_mod hb n
  let D := step6 (t := 6 + dim base n) (by omega) (step6 hh (lower base hb n))
  refine (mem_cast (Nat.add_assoc 6 6 (dim base n)).symm D r (Fin.append a x)).trans ?_
  change _ ∈ (step6 _ (step6 _ (lower base hb n))).S r ↔ _
  have ha : Fin.append (split6 a).1 (split6 a).2 = a := (Fin.appendEquiv 6 6).apply_symm_apply a
  have he : Fin.append a x ∘ Fin.cast (Nat.add_assoc 6 6 (dim base n)).symm =
      Fin.append (split6 a).1 (Fin.append (split6 a).2 x) := by
    calc
      _ = Fin.append (Fin.append (split6 a).1 (split6 a).2) x ∘
          Fin.cast (Nat.add_assoc 6 6 (dim base n)).symm := by rw [ha]
      _ = _ := by rw [Fin.append_assoc]; rfl
  rw [he, step6_mem, step6_mem]

private theorem split6_zero : split6 (zero 12) = (zero 6, zero 6) := by
  apply (Fin.appendEquiv 6 6).injective
  change (Fin.appendEquiv 6 6) ((Fin.appendEquiv 6 6).symm _) = Fin.append (zero 6) (zero 6)
  simp

/-- At every lower level the central twelve-bit address carries that same level. -/
theorem lower_central_mem {base n : ℕ} (hb : base = 0 ∨ base = 6)
    (r : ℕ) (hr : r ≤ 3) (x : Cube (dim base n)) :
    Fin.append (zero 12) x ∈ (lower base hb (n+1)).S r ↔ x ∈ (lower base hb n).S r := by
  rw [lower_succ_mem, split6_zero, nestedCode_zero hr, nestedCode_zero hr]

/-- Lower level one consists of the common centre. -/
theorem lower_one {base n : ℕ} (hb : base = 0 ∨ base = 6) :
    (lower base hb n).S 1 = {zero _} := by
  obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp (lower base hb n).one
  have hd := lower_radius hb 1 (by decide) x (by simp [hx])
  simpa [dist_eq_zero.mp (Nat.eq_zero_of_le_zero hd)] using hx

/-- A certified four-neighbour address table, with a bound on the translated
weight of each positive address and the exact label multiplicities. -/
structure Row (k : ℕ) where
  width : k = 4 ∨ k = 8 ∨ k = 12
  raw : ℕ → ℕ
  center : Fin (2^k)
  bounded : ∀ a : Fin (2^k), raw a ≤ 4
  central : raw center = 4
  radius : ∀ a : Fin (2^k), 0 < raw a →
    dist (bits k a) (bits k center) + 2*(raw a-1) ≤ 8
  top : ∀ a : Fin (2^k), raw a = 4 → a = center
  cert : ∀ a : Cube k, Fibres.Derives k (raw ∘ addressCode) (fun _ => False) a 4
  count : ∀ (c : ℕ → ℕ), c 0 = 0 →
    (∑ a ∈ Finset.range (2^k), c (raw a)) =
      c 4 + (3*k/4)*c 3 + (k*(k-1)/4)*c 2 + (k*(k-1)*(k-2)/24)*c 1

private theorem addressCode_bits {k : ℕ} (a : Fin (2^k)) : addressCode (bits k a) = a.val :=
  congrArg Fin.val ((Fibres.addressEquiv k).symm_apply_apply a)

def Row.label {k : ℕ} (R : Row k) (a : Cube k) : ℕ :=
  R.raw (addressCode (shift (bits k R.center) a))

@[simp] theorem Row.label_zero {k : ℕ} (R : Row k) : R.label (zero k) = 4 := by
  simpa [Row.label, addressCode_bits] using R.central

theorem Row.label_bounded {k : ℕ} (R : Row k) (a : Cube k) : R.label a ≤ 4 :=
  R.bounded ((Fibres.addressEquiv k).symm (shift (bits k R.center) a))

def Row.place {k t : ℕ} (R : Row k) (D : Even.Family t) : Set (Cube (k+t)) :=
  Fibres.layout (centeredFrame (bits k R.center) t) D.S (R.raw ∘ addressCode)

theorem Row.place_mem {k t : ℕ} (R : Row k) (D : Even.Family t) (a : Cube k) (x : Cube t) :
    Fin.append a x ∈ R.place D ↔ x ∈ D.S (R.label a) := by
  constructor
  · rintro ⟨b,y,hy,he⟩
    change Fin.append a x = Fin.append (shift (bits k R.center) b) y at he
    obtain ⟨ha,hx⟩ := Fibres.appendInj he
    have hs := (shift (bits k R.center)).symm_apply_eq.mpr ha
    rw [shift_symm] at hs
    simpa only [Row.label, hs, hx, Function.comp_apply] using hy
  · intro hx
    refine ⟨(shift (bits k R.center)).symm a,x, hx, ?_⟩
    change Fin.append a x = Fin.append (shift (bits k R.center) ((shift (bits k R.center)).symm a)) x
    rw [Equiv.apply_symm_apply]

theorem Row.place_percolates {k t : ℕ} (R : Row k) (D : Even.Family t) :
    Percolates (hypercube (k+t)) 4 (R.place D) := by
  intro v
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv k t).surjective v
  have h := Fibres.label_sound (A := R.place D) (centeredFrame (bits k R.center) t)
    D.S D.nested D.percolates (R.raw ∘ addressCode)
    (fun b => R.bounded ((Fibres.addressEquiv k).symm b))
    (fun b y hy => ⟨b,y,hy,rfl⟩) (fun _ => False) (fun _ h => h.elim)
    (R.cert ((shift (bits k R.center)).symm a)) x (by simp [Fibres.sites])
  change Fibres.Eventually (hypercube (k+t)) (R.place D)
    (Fin.append (shift (bits k R.center) ((shift (bits k R.center)).symm a)) x) at h
  rwa [Equiv.apply_symm_apply] at h

theorem Row.place_cost {k t : ℕ} (R : Row k) (D : Even.Family t) (ht : t % 6 = 0) :
    (R.place D).ncard = Budget.target (k+t) := by
  obtain ⟨q,rfl⟩ : ∃ q, t = 6*q := ⟨t/6, by omega⟩
  have h := Budget.labelled_cost q k R.width
  unfold Row.place
  rw [Fibres.layout_table_ncard, R.count (fun j => (D.S j).ncard) (by simp [D.zero]),
    D.one, D.two, D.three, D.four]
  simpa [Nat.add_comm k] using h

theorem Row.place_radius {k t : ℕ} (R : Row k) (D : Even.Family t)
    (hlo : ∀ j ≤ 3, ∀ x ∈ D.S j, dist x (zero t) ≤ 2*(j-1))
    (hhi : ∀ x ∈ D.S 4, dist x (zero t) ≤ 8)
    (v : Cube (k+t)) (hv : v ∈ R.place D) : dist v (zero _) ≤ 8 := by
  rcases hv with ⟨a,x,hx,rfl⟩
  change dist (Fin.append (shift (bits k R.center) a) x) _ ≤ _
  rw [← append_zero k t, dist_append, dist_shift, shift_zero]
  let b := (Fibres.addressEquiv k).symm a
  have he : bits k b = a := (Fibres.addressEquiv k).apply_symm_apply a
  change x ∈ D.S (R.raw b) at hx
  have hp : 0 < R.raw b := by
    by_contra! h
    rw [show R.raw b = 0 by omega, D.zero] at hx
    exact hx
  by_cases hh : R.raw b = 4
  · have eq := congrArg (fun z : Fin (2^k) => bits k z) (R.top b hh)
    rw [he] at eq
    simpa [eq] using hhi x (hh ▸ hx)
  · have hb := hlo _ (show R.raw b ≤ 3 from by have := R.bounded b; omega) x hx
    have hr := R.radius b hp
    rw [he] at hr
    omega

private theorem countRow {k : ℕ} {raw : ℕ → ℕ} (bound : ∀ a : Fin (2^k), raw a ≤ 4)
    (m1 : ((Finset.range (2^k)).filter (fun a => raw a = 1)).card = k*(k-1)*(k-2)/24)
    (m2 : ((Finset.range (2^k)).filter (fun a => raw a = 2)).card = k*(k-1)/4)
    (m3 : ((Finset.range (2^k)).filter (fun a => raw a = 3)).card = 3*k/4)
    (m4 : ((Finset.range (2^k)).filter (fun a => raw a = 4)).card = 1)
    (c : ℕ → ℕ) (h0 : c 0 = 0) :
    (∑ a ∈ Finset.range (2^k), c (raw a)) =
      c 4 + (3*k/4)*c 3 + (k*(k-1)/4)*c 2 + (k*(k-1)*(k-2)/24)*c 1 := by
  calc
    _ = ∑ a ∈ Finset.range (2^k),
        ((if raw a = 4 then c 4 else 0) + (if raw a = 3 then c 3 else 0) +
          (if raw a = 2 then c 2 else 0) + (if raw a = 1 then c 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hb := bound ⟨a, Finset.mem_range.mp ha⟩
      change raw a ≤ 4 at hb
      interval_cases h : raw a <;> simp [h0]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const_nat,
        m1, m2, m3, m4, one_mul]

private def rawSummary {k : ℕ} (width : k = 4 ∨ k = 8 ∨ k = 12)
    (g₁ g₂ g₃ : List ℕ) (center : Fin (2^k))
    (cert : ∀ a : Cube k,
      Fibres.Derives k (Fibres.rawLabel g₁ g₂ g₃ [center.val] ∘ addressCode) (fun _ => False) a 4)
    (valid : ∀ p ∈ [(g₁,1),(g₂,2),(g₃,3),([center.val],4)],
      ∀ a ∈ p.1, a < 2^k ∧ Fibres.rawLabel g₁ g₂ g₃ [center.val] a = p.2 ∧
        dist (bits k a) (bits k center) + 2*(p.2-1) ≤ 8)
    (m1 : g₁.toFinset.card = k*(k-1)*(k-2)/24)
    (m2 : g₂.toFinset.card = k*(k-1)/4)
    (m3 : g₃.toFinset.card = 3*k/4) :
    Row k := by
  let L := Fibres.rawLabel g₁ g₂ g₃ [center.val]
  have bounded (a : Fin (2^k)) : L a ≤ 4 := by
    unfold L Fibres.rawLabel
    split_ifs <;> decide
  have membership (a : ℕ) (ha : 0 < L a) :
      ∃ g, (g, L a) ∈ [(g₁,1),(g₂,2),(g₃,3),([center.val],4)] ∧ a ∈ g := by
    unfold L Fibres.rawLabel at *
    split_ifs with h₄ h₃ h₂ h₁
    · exact ⟨_, by simp, List.contains_iff_mem.mp h₄⟩
    · exact ⟨_, by simp, List.contains_iff_mem.mp h₃⟩
    · exact ⟨_, by simp, List.contains_iff_mem.mp h₂⟩
    · exact ⟨_, by simp, List.contains_iff_mem.mp h₁⟩
    · simp_all
  have group (a : ℕ) (p : List ℕ × ℕ)
      (hp : p ∈ [(g₁,1),(g₂,2),(g₃,3),([center.val],4)]) :
      (a < 2^k ∧ L a = p.2) ↔ a ∈ p.1 := by
    refine ⟨?_, fun hm => ⟨(valid p hp a hm).1,(valid p hp a hm).2.1⟩⟩
    intro h
    have hpos : 0 < p.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨g,hg,ha⟩ := membership a (by omega)
    rw [h.2] at hg
    have same : g = p.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hg
      rcases hp with rfl | rfl | rfl | rfl <;> simp_all
    simpa [same] using ha
  have filter_eq (p : List ℕ × ℕ)
      (hp : p ∈ [(g₁,1),(g₂,2),(g₃,3),([center.val],4)]) :
      ((Finset.range (2^k)).filter (fun a => L a = p.2)) = p.1.toFinset := by
    ext a
    simpa only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] using group a p hp
  refine ⟨width,L,center,bounded,?_,?_,?_,cert,countRow bounded ?_ ?_ ?_ ?_⟩
  · exact (valid ([center.val],4) (by simp) center.val (by simp)).2.1
  · intro a ha
    obtain ⟨g,hg,hm⟩ := membership a ha
    exact (valid (g,L a) hg a hm).2.2
  · intro a ha
    apply Fin.ext
    have hm := (group a ([center.val],4) (by simp)).mp ⟨a.isLt,ha⟩
    simpa using hm
  · simpa only [filter_eq (g₁,1) (by simp)] using m1
  · simpa only [filter_eq (g₂,2) (by simp)] using m2
  · simpa only [filter_eq (g₃,3) (by simp)] using m3
  · rw [filter_eq ([center.val],4) (by simp)]
    simp

set_option maxRecDepth 8192 in
def row4 : Row 4 :=
  rawSummary (Or.inl rfl) _ _ _ ⟨6, by decide⟩ Fibres.ordinary4
    (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def row8 : Row 8 :=
  rawSummary (Or.inr (Or.inl rfl)) _ _ _ ⟨102, by decide⟩ Fibres.ordinary8
    (by decide +kernel) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def row12 : Row 12 :=
  rawSummary (Or.inr (Or.inr rfl)) _ _ _ ⟨17, by decide⟩ Fibres.paperOrdinary12
    (by decide +kernel) (by decide) (by decide) (by decide)

private def withFour {t : ℕ} (L : Nested.Family t) (A : Set (Cube t))
    (hc : A.ncard = Budget.target t) (hp : Percolates (hypercube t) 4 A) : Even.Family t where
  S j := if j = 4 then A else L.S j
  zero := L.zero
  one := L.one
  two := L.two
  three := L.three
  four := hc
  nested i j hij hj := by
    simpa [show i ≠ 4 by omega, show j ≠ 4 by omega] using L.nested i j hij (by omega)
  percolates j hj := by
    by_cases h : j = 4
    · subst j; simpa using hp
    · simpa [h] using L.percolates j (by omega)

-- The zero and six-dimensional bases are kept intact in every section.
-- This is Noel's eighteen-seed set, as used in Q6 and in the paper.
private def sixSeeds : List ℕ :=
  [33, 34, 3, 4, 39, 10, 45, 46, 48, 18, 53, 54, 23, 24, 59, 60, 29, 30]

private def sixTimes : Marked.Table :=
  .fork (.leaf 0x100020300010100000303040102000300010100010200030304000502000104)
    (.leaf 0x201000401000203030004050001010003000405000303040405050603040005)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem sixChecked :
    Marked.checkBlock (Marked.verifyAt 6 (fun x => sixSeeds.contains x) sixTimes.get) 6 0 = true := by
  decide +kernel

private def sixSet : Set (Cube 6) := ↑(sixSeeds.toFinset.image (bits 6))

private theorem sixSet_card : sixSet.ncard = Budget.target 6 := by
  have hb : ∀ a ∈ sixSeeds, a < 64 := by decide
  unfold sixSet
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · decide
  · intro a ha b hb' he
    exact bits_inj (hb a (List.mem_toFinset.mp ha)) (hb b (List.mem_toFinset.mp hb')) he

private theorem sixSet_percolates : Percolates (hypercube 6) 4 sixSet := by
  intro v
  obtain ⟨x,rfl⟩ := bits_surj 6 v
  refine encoded_eventually (seed := fun y => sixSeeds.contains y) ?_ (Marked.certified sixChecked _ x.isLt)
  intro y _ hy
  exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr (List.contains_iff_mem.mp hy),rfl⟩

private def baseFour (base : ℕ) (hb : base = 0 ∨ base = 6) :
    {A : Set (Cube base) // A.ncard = Budget.target base ∧ Percolates (hypercube base) 4 A} :=
  if h : base = 0 then h.symm ▸
    ⟨Set.univ, by simp [Budget.target, Cube], fun x => ⟨0, Set.mem_univ x⟩⟩
  else (hb.resolve_left h).symm ▸ ⟨sixSet, sixSet_card, sixSet_percolates⟩

/-- The suffix family uses the centred twelve-coordinate row at threshold four. -/
def familyWith (R : Row 12) (base : ℕ) (hb : base = 0 ∨ base = 6) :
    (n : ℕ) → Even.Family (dim base n)
  | 0 => withFour (lower base hb 0) (baseFour base hb).val
      (baseFour base hb).property.1 (baseFour base hb).property.2
  | n+1 =>
      let D := familyWith R base hb n
      withFour (lower base hb (n+1)) (R.place D)
        (R.place_cost D (dim_mod hb n)) (R.place_percolates D)

@[simp] theorem familyWith_lower (R : Row 12) {base n j : ℕ} (hb : base = 0 ∨ base = 6)
    (hj : j ≤ 3) : (familyWith R base hb n).S j = (lower base hb n).S j := by
  cases n <;> simp [familyWith, withFour, show j ≠ 4 by omega]

theorem familyWith_one (R : Row 12) {base n : ℕ} (hb : base = 0 ∨ base = 6) :
    (familyWith R base hb n).S 1 = {zero _} := by
  rw [familyWith_lower _ hb (by decide), lower_one hb]

@[simp] theorem familyWith_succ_four (R : Row 12) {base n : ℕ} (hb : base = 0 ∨ base = 6) :
    (familyWith R base hb (n+1)).S 4 = R.place (familyWith R base hb n) := by
  rfl

theorem familyWith_radius (R : Row 12) {base n : ℕ} (hb : base = 0 ∨ base = 6)
    (v : Cube (dim base n)) (hv : v ∈ (familyWith R base hb n).S 4) :
    dist v (zero _) ≤ 8 := by
  induction n with
  | zero =>
    exact (dist_le_dim _ _).trans (by change base ≤ 8; rcases hb with rfl | rfl <;> decide)
  | succ n ih =>
    rw [familyWith_succ_four] at hv
    apply R.place_radius (familyWith R base hb n) _ ih v hv
    intro j hj x hx
    rw [familyWith_lower R hb hj] at hx
    exact lower_radius hb j hj x hx

private theorem adj_diff {d : ℕ} {x y : Cube d} (h : (hypercube d).Adj x y) : DiffOne x y := by
  rcases h.2 with h | ⟨i,hi,he⟩
  · exact h
  · exact ⟨i,Ne.symm hi,fun j hj => (he j hj).symm⟩

private theorem diff_adj {d : ℕ} {x y : Cube d} (h : DiffOne x y) : (hypercube d).Adj x y := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨fun h => hi (congrFun h i), Or.inl ⟨i,hi,he⟩⟩

/-- A single flip in appended coordinates lies in one of the two blocks. -/
theorem append_adj_cases {k t : ℕ} {a b : Cube k} {x y : Cube t}
    (h : (hypercube (k+t)).Adj (Fin.append a x) (Fin.append b y)) :
    ((hypercube k).Adj a b ∧ x = y) ∨ (a = b ∧ (hypercube t).Adj x y) := by
  obtain ⟨i, hi, he⟩ := adj_diff h
  revert hi he
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · intro hn he
    left
    refine ⟨diff_adj ⟨j, by simpa using hn, ?_⟩, ?_⟩
    · intro l hl
      simpa using he (Fin.castAdd t l) (fun h => hl (Fin.castAdd_injective _ _ h))
    · funext l
      simpa using he (Fin.natAdd k l) (by intro h; have h' := congrArg Fin.val h; simp at h'; omega)
  · intro hn he
    right
    refine ⟨?_, diff_adj ⟨j, by simpa using hn, ?_⟩⟩
    · funext l
      simpa using he (Fin.castAdd t l) (by intro h; have h' := congrArg Fin.val h; simp at h'; omega)
    · intro l hl
      simpa using he (Fin.natAdd k l) (fun h => hl (Fin.natAdd_injective _ _ h))

/-- The coordinate maps used by the proof are generated by retaining a whole
prefix, inserting an all-zero prefix, and taking the identity section. -/
inductive CoordinateSection : {b d : ℕ} → (Cube b → Cube d) → Prop
  | id (d : ℕ) : CoordinateSection (id : Cube d → Cube d)
  | keep {b d : ℕ} {e : Cube b → Cube d} (k : ℕ) :
      CoordinateSection e →
      CoordinateSection (fun w : Cube (k+b) =>
        let p := (Fin.appendEquiv k b).symm w
        Fin.append p.1 (e p.2))
  | drop {b d : ℕ} {e : Cube b → Cube d} (k : ℕ) :
      CoordinateSection e → CoordinateSection (fun x => Fin.append (zero k) (e x))

private def keepPrefix {b d : ℕ} (k : ℕ) (e : Cube b ↪ Cube d) : Cube (k+b) ↪ Cube (k+d) :=
  ⟨fun w =>
    let p := (Fin.appendEquiv k b).symm w
    Fin.append p.1 (e p.2), fun x y h => by
      obtain ⟨h₁,h₂⟩ := Fibres.appendInj h
      exact (Fin.appendEquiv k b).symm.injective (Prod.ext h₁ (e.injective h₂))⟩

@[simp] private theorem keepPrefix_apply {b d k : ℕ} (e : Cube b ↪ Cube d) (a : Cube k) (x : Cube b) :
    keepPrefix k e (Fin.append a x) = Fin.append a (e x) := by
  change Fin.append ((Fin.appendEquiv k b).symm ((Fin.appendEquiv k b) (a,x))).1
    (e ((Fin.appendEquiv k b).symm ((Fin.appendEquiv k b) (a,x))).2) = _
  rw [Equiv.symm_apply_apply]

private theorem keepPrefix_adj {b d : ℕ} (k : ℕ) (e : Cube b ↪ Cube d)
    (he : ∀ {x y}, (hypercube b).Adj x y → (hypercube d).Adj (e x) (e y))
    {u v : Cube (k+b)} (h : (hypercube (k+b)).Adj u v) :
    (hypercube (k+d)).Adj (keepPrefix k e u) (keepPrefix k e v) := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv k b).surjective u
  obtain ⟨⟨a',x'⟩,rfl⟩ := (Fin.appendEquiv k b).surjective v
  change (hypercube (k+b)).Adj (Fin.append a x) (Fin.append a' x') at h
  change (hypercube (k+d)).Adj (keepPrefix k e (Fin.append a x)) (keepPrefix k e (Fin.append a' x'))
  rw [keepPrefix_apply, keepPrefix_apply]
  rcases append_adj_cases h with ⟨ha,rfl⟩ | ⟨rfl,hx⟩
  · exact Fibres.appendAcross _ ha
  · exact Fibres.appendWithin _ (he hx)

private def dropPrefix {b d : ℕ} (k : ℕ) (e : Cube b ↪ Cube d) : Cube b ↪ Cube (k+d) :=
  ⟨fun x => Fin.append (zero k) (e x), fun _ _ h => e.injective (Fibres.appendInj h).2⟩

private def weightSum {d : ℕ} (T : List (Cube d)) : ℕ := (T.map (fun x => dist x (zero d))).sum

private def headWeight {d : ℕ} (T : List (Cube (12+d))) : ℕ :=
  (T.map (fun x => dist ((Fin.appendEquiv 12 d).symm x).1 (zero 12))).sum

private def tailTargets {d : ℕ} (T : List (Cube (12+d))) : List (Cube d) :=
  T.map (fun x => ((Fin.appendEquiv 12 d).symm x).2)

private theorem weightSum_split {d : ℕ} (T : List (Cube (12+d))) :
    weightSum T = headWeight T + weightSum (tailTargets T) := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.appendEquiv 12 d).surjective x
    change weightSum (Fin.append a y :: T) =
      headWeight ((Fin.appendEquiv 12 d) (a,y) :: T) +
        weightSum (tailTargets ((Fin.appendEquiv 12 d) (a,y) :: T))
    simp only [weightSum, headWeight, tailTargets, List.map_cons, List.sum_cons,
      Equiv.symm_apply_apply] at ih ⊢
    rw [← append_zero 12 d, dist_append]
    simp only [append_zero]
    omega

private theorem head_zero_of_sum_zero {d : ℕ} {T : List (Cube (12+d))}
    (h : headWeight T = 0) {x : Cube (12+d)} (hx : x ∈ T) :
    ((Fin.appendEquiv 12 d).symm x).1 = zero 12 := by
  apply dist_eq_zero.mp
  have hs : ∀ (L : List ℕ), ∀ q ∈ L, q ≤ L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact (ih q hq).trans (by simp)
  have hh := hs _ _ (List.mem_map_of_mem hx (f := fun z => dist ((Fin.appendEquiv 12 d).symm z).1 (zero 12)))
  change _ ≤ headWeight T at hh
  omega

theorem Row.place_keep {k b d : ℕ} (R : Row k) (B : Even.Family b) (D : Even.Family d)
    (e : Cube b ↪ Cube d) (he : ∀ j ≤ 4, e '' B.S j ⊆ D.S j) :
    keepPrefix k e '' R.place B ⊆ R.place D := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv k b).surjective u
  change Fin.append a x ∈ R.place B at hu
  change keepPrefix k e (Fin.append a x) ∈ R.place D
  rw [keepPrefix_apply, R.place_mem]
  exact he _ (R.label_bounded a) ⟨x,(R.place_mem B a x).mp hu,rfl⟩

private theorem familyWith_central_mem (R : Row 12) {base n j : ℕ} (hb : base = 0 ∨ base = 6)
    (hj : j ≤ 4) (x : Cube (dim base n)) :
    Fin.append (zero 12) x ∈ (familyWith R base hb (n+1)).S j ↔
      x ∈ (familyWith R base hb n).S j := by
  by_cases h : j = 4
  · subst j
    rw [familyWith_succ_four, R.place_mem, R.label_zero]
  · have hl : j ≤ 3 := by omega
    rw [familyWith_lower R hb hl, familyWith_lower R hb hl, lower_central_mem hb j hl]

private theorem familyWith_keep (R : Row 12) {base b d : ℕ} (hb : base = 0 ∨ base = 6)
    (e : Cube (dim base b) ↪ Cube (dim base d))
    (he : ∀ j ≤ 4, e '' (familyWith R base hb b).S j ⊆ (familyWith R base hb d).S j)
    (j : ℕ) (hj : j ≤ 4) :
    keepPrefix 12 e '' (familyWith R base hb (b+1)).S j ⊆ (familyWith R base hb (d+1)).S j := by
  by_cases h : j = 4
  · subst j
    rw [familyWith_succ_four, familyWith_succ_four]
    exact R.place_keep _ _ e he
  · have hj' : j ≤ 3 := by omega
    rw [familyWith_lower R hb hj', familyWith_lower R hb hj']
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 12 (dim base b)).surjective u
    change Fin.append a x ∈ (lower base hb (b+1)).S j at hu
    change keepPrefix 12 e (Fin.append a x) ∈ (lower base hb (d+1)).S j
    rw [keepPrefix_apply, lower_succ_mem]
    rw [lower_succ_mem] at hu
    let l := nestedCode j (split6 a).1
    have hl := (nestedCode_mono le_rfl hj' (split6 a).1).2.trans hj'
    have hll := (nestedCode_mono le_rfl hl (split6 a).2).2.trans hl
    have ha := he (nestedCode l (split6 a).2) (hll.trans (by decide))
    rw [familyWith_lower R hb hll, familyWith_lower R hb hll] at ha
    exact ha ⟨x,hu,rfl⟩

/-- All supplied vertices survive a common section. Each retained block can
be charged to a differing coordinate in at least one of the supplied vertices. -/
private theorem suffix_section_with (R : Row 12) (base n : ℕ) (hb : base = 0 ∨ base = 6)
    (T : List (Cube (dim base n))) :
    ∃ b, dim base b ≤ base + 12 * weightSum T ∧
      ∃ e : Cube (dim base b) ↪ Cube (dim base n),
        CoordinateSection e ∧
        (∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (e x) (e y)) ∧
        e (zero _) = zero _ ∧
        (∀ x ∈ T, x ∈ Set.range e) ∧
        (∀ j ≤ 4, e '' (familyWith R base hb b).S j ⊆ (familyWith R base hb n).S j) := by
  induction n with
  | zero =>
    exact ⟨0, Nat.le_add_right _ _, Function.Embedding.refl _, CoordinateSection.id _, fun h => h,
      rfl, fun x _ => ⟨x,rfl⟩, fun j _ => (by rintro _ ⟨x,hx,rfl⟩; exact hx)⟩
  | succ n ih =>
    obtain ⟨b,hb',e,hcoordinate,hadj,hzero,hrange,hseeds⟩ := ih (tailTargets T)
    have hweights := weightSum_split T
    by_cases h : headWeight T = 0
    · refine ⟨b,by omega,dropPrefix 12 e,CoordinateSection.drop 12 hcoordinate,
        fun h => Fibres.appendWithin _ (hadj h),?_,?_,?_⟩
      · change Fin.append (zero 12) (e (zero _)) = _
        rw [hzero, append_zero]
      · intro w hw
        obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 12 (dim base n)).surjective w
        have ha := head_zero_of_sum_zero h hw
        rw [Equiv.symm_apply_apply] at ha
        change a = zero 12 at ha
        subst a
        obtain ⟨y,hy⟩ := hrange x (by
          have hm := List.mem_map_of_mem hw (f := fun z => ((Fin.appendEquiv 12 (dim base n)).symm z).2)
          simpa [tailTargets] using hm)
        exact ⟨y,by change Fin.append (zero 12) (e y) = Fin.append (zero 12) x; rw [hy]⟩
      · rintro j hj _ ⟨x,hx,rfl⟩
        apply (familyWith_central_mem R hb hj _).mpr
        exact hseeds j hj ⟨x,hx,rfl⟩
    · refine ⟨b+1,by change 12 + dim base b ≤ _; omega,
        keepPrefix 12 e,CoordinateSection.keep 12 hcoordinate,keepPrefix_adj 12 e hadj,?_,?_,?_⟩
      · rw [← append_zero 12 (dim base b),keepPrefix_apply,hzero,append_zero]
      · intro w hw
        obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv 12 (dim base n)).surjective w
        obtain ⟨y,hy⟩ := hrange x (by
          have hm := List.mem_map_of_mem hw (f := fun z => ((Fin.appendEquiv 12 (dim base n)).symm z).2)
          simpa [tailTargets] using hm)
        exact ⟨Fin.append a y, by rw [keepPrefix_apply,hy]; rfl⟩
      · exact familyWith_keep R hb e hseeds

/-- The centred suffix family of the paper. -/
def family (base n : ℕ) (hb : base = 0 ∨ base = 6) : Even.Family (dim base n) :=
  familyWith row12 base hb n

theorem family_one {base n : ℕ} (hb : base = 0 ∨ base = 6) :
    (family base n hb).S 1 = {zero _} := familyWith_one row12 hb

theorem family_radius {base n : ℕ} (hb : base = 0 ∨ base = 6)
    (x : Cube (dim base n)) (hx : x ∈ (family base n hb).S 4) :
    dist x (zero _) ≤ 8 := familyWith_radius row12 hb x hx

theorem family_lower_radius {base n : ℕ} (hb : base = 0 ∨ base = 6)
    (j : ℕ) (hj : j ≤ 3) (x : Cube (dim base n)) (hx : x ∈ (family base n hb).S j) :
    dist x (zero _) ≤ 2*(j-1) := by
  rw [family, familyWith_lower row12 hb hj] at hx
  exact lower_radius hb j hj x hx

/-- All supplied suffixes survive a common section, including the final block. -/
theorem suffix_section (base n : ℕ) (hb : base = 0 ∨ base = 6) (T : List (Cube (dim base n))) :
    ∃ b, dim base b ≤ base + 12 * (T.map (fun x => dist x (zero _))).sum ∧
      ∃ e : Cube (dim base b) ↪ Cube (dim base n),
        (∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (e x) (e y)) ∧
        e (zero _) = zero _ ∧ (∀ x ∈ T, x ∈ Set.range e) ∧
        (∀ j ≤ 4, e '' (family base b hb).S j ⊆ (family base n hb).S j) := by
  obtain ⟨b,hb',e,_,h⟩ := suffix_section_with row12 base n hb T
  exact ⟨b,hb',e,h⟩

private theorem outer_sections {k base n : ℕ} (R : Row k) (hb : base = 0 ∨ base = 6)
    (w : Cube (k + dim base n)) :
    ∃ b ≤ 18 + 12 * dist w (zero _), ∃ e : Cube b ↪ Cube (k + dim base n),
      CoordinateSection e ∧
      (∀ {x y}, (hypercube _).Adj x y → (hypercube _).Adj (e x) (e y)) ∧
      ∃ B : Set (Cube b), Percolates (hypercube b) 4 B ∧
        e '' B ⊆ R.place (family base n hb) ∧ w ∈ Set.range e := by
  obtain ⟨⟨a,x⟩,rfl⟩ := (Fin.appendEquiv k (dim base n)).surjective w
  obtain ⟨b,hb',e,hc,ha,_,hr,hs⟩ := suffix_section_with row12 base n hb [x]
  refine ⟨k+dim base b,?_,keepPrefix k e,CoordinateSection.keep k hc,keepPrefix_adj k e ha,
    R.place (family base b hb),R.place_percolates _,R.place_keep _ _ e hs,?_⟩
  · have hk : k ≤ 12 := by rcases R.width with rfl | rfl | rfl <;> decide
    have hh : base ≤ 6 := by rcases hb with rfl | rfl <;> decide
    simp [weightSum] at hb'
    change _ ≤ 18 + 12 * dist (Fin.append a x) _
    rw [← append_zero k (dim base n), dist_append]
    omega
  · obtain ⟨y,hy⟩ := hr x (by simp)
    exact ⟨Fin.append a y, by rw [keepPrefix_apply, hy]; rfl⟩

/-- An optimal radius-eight witness in each even dimension, with a bounded
coordinate section containing any specified target vertex. -/
theorem even_witness (d : ℕ) (he : d % 2 = 0) :
    ∃ A : Set (Cube d), A.ncard = m (hypercube d) 4 ∧
      (∀ x ∈ A, dist x (zero d) ≤ 8) ∧
      ∀ x : Cube d, ∃ b ≤ 18 + 12 * dist x (zero d), ∃ e : Cube b ↪ Cube d,
        CoordinateSection e ∧
        (∀ {u v}, (hypercube _).Adj u v → (hypercube _).Adj (e u) (e v)) ∧
        ∃ B : Set (Cube b), Percolates (hypercube b) 4 B ∧ e '' B ⊆ A ∧ x ∈ Set.range e := by
  have full (A : Set (Cube d)) (hcard : A.ncard = m (hypercube d) 4)
      (hp : Percolates (hypercube d) 4 A) (hd : d ≤ 6) :
      ∃ A : Set (Cube d), A.ncard = m (hypercube d) 4 ∧
        (∀ x ∈ A, dist x (zero d) ≤ 8) ∧
        ∀ x : Cube d, ∃ b ≤ 18 + 12 * dist x (zero d), ∃ e : Cube b ↪ Cube d,
          CoordinateSection e ∧
          (∀ {u v}, (hypercube _).Adj u v → (hypercube _).Adj (e u) (e v)) ∧
          ∃ B : Set (Cube b), Percolates (hypercube b) 4 B ∧ e '' B ⊆ A ∧ x ∈ Set.range e := by
    refine ⟨A,hcard,fun x _ => (dist_le_dim x _).trans (by omega),fun x => ?_⟩
    exact ⟨d,by omega,Function.Embedding.refl _,CoordinateSection.id _,fun h => h,A,hp,
      (by rintro _ ⟨x,hx,rfl⟩; exact hx),⟨x,rfl⟩⟩
  by_cases hd : d < 4
  · refine full Set.univ ?_ (fun _ => ⟨0,Set.mem_univ _⟩) (by omega)
    rw [Even.exact_even d he, if_pos hd]
    simp [Cube]
  by_cases h6 : d = 6
  · subst d
    exact full sixSet (sixSet_card.trans (Even.exact_even 6 he).symm) sixSet_percolates (by decide)
  have shape : ∃ (k : ℕ) (_ : Row k) (base n : ℕ), (base = 0 ∨ base = 6) ∧ d = k + dim base n := by
    have make (k : ℕ) (R : Row k) (hk : k ≤ d) (hm : (d-k) % 6 = 0) :
        ∃ (k : ℕ) (_ : Row k) (base n : ℕ), (base = 0 ∨ base = 6) ∧ d = k + dim base n := by
      by_cases h : (d-k) % 12 = 0
      · exact ⟨k,R,0,(d-k)/12,Or.inl rfl,by rw [dim_eq]; omega⟩
      · exact ⟨k,R,6,(d-k)/12,Or.inr rfl,by rw [dim_eq]; omega⟩
    by_cases h4 : d % 6 = 4
    · exact make 4 row4 (by omega) (by omega)
    by_cases h8 : d % 6 = 2
    · exact make 8 row8 (by omega) (by omega)
    · exact make 12 row12 (by omega) (by omega)
  obtain ⟨k,R,base,n,hb,rfl⟩ := shape
  let D := family base n hb
  refine ⟨R.place D, ?_, ?_, outer_sections R hb⟩
  · rw [Even.exact_even _ he, if_neg hd]
    exact R.place_cost D (dim_mod hb n)
  · apply R.place_radius D (family_lower_radius hb) (family_radius hb)

private theorem bounded_infection {d : ℕ} {A : Set (Cube d)} {x : Cube d}
    {b : ℕ} (e : Cube b ↪ Cube d)
    (adj : ∀ {u v}, (hypercube _).Adj u v → (hypercube _).Adj (e u) (e v))
    {B : Set (Cube b)} (hp : Percolates (hypercube _) 4 B)
    (hs : e '' B ⊆ A) (hx : x ∈ Set.range e) :
    x ∈ infectIter (hypercube d) 4 A (2^b) := by
  obtain ⟨v,rfl⟩ := hx
  apply iter_image e adj hs 4 (2^b)
  rw [Time.cube_full_by_card hp]
  exact ⟨v, Set.mem_univ _,rfl⟩

/-- The radius-eight optimal witness fills the weight-three ball by round
2^54, and thereafter fills one new Hamming layer per round. -/
theorem even_localized_time (d : ℕ) (he : d % 2 = 0) (o : Cube d) :
    Time.tR d 8 o ≤ ((2^54 + (d-3) : ℕ) : WithTop ℕ) := by
  obtain ⟨A,hcard,hR,hsections⟩ := even_witness d he
  let E := shift o
  have hfull : infectIter (hypercube d) 4 (E '' A) (2^54 + (d-3)) = Set.univ := by
    apply Time.full_after_ball_three (o := o)
    intro x hx
    let y := E.symm x
    have hd : dist y (zero d) = dist x o := by
      change dist ((shift o).symm x) (zero d) = _
      rw [shift_symm, dist_shift, shift_zero]
    obtain ⟨b,hb,e,_,ha,B,hp,hs,hr⟩ := hsections y
    have hbound : b ≤ 54 := by omega
    have hin := bounded_infection e ha hp hs hr
    have he : x = E y := (E.apply_symm_apply x).symm
    rw [he]
    apply iter_image E.toEmbedding (shift_adj o) Set.Subset.rfl 4 (2^54)
    exact ⟨y,iter_mono_time _ _ (Nat.pow_le_pow_right (by decide) hbound) hin,rfl⟩
  apply le_trans (Time.tR_le (A := E '' A) ?_ ?_) (Time.time_le hfull)
  · simpa [Set.ncard_image_of_injective _ E.injective] using hcard
  · rintro x ⟨y,hy,rfl⟩
    change dist (shift o y) o ≤ 8
    have hh : shift o o = zero d := by ext i; simp [zero]
    rw [dist_shift, hh]
    exact hR y hy

end
end Hypercube.EvenSections
