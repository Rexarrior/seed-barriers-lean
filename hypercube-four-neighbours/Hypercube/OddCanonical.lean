import Hypercube.Charts

import Hypercube.OddSections
import Hypercube.EvenSections
import Hypercube.ExteriorSections
import Hypercube.ExteriorBases
import Hypercube.PaperLayout12

/-! The three punctured address tables used by the localized odd witness. -/
namespace Hypercube.OddSections

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open Fibres (Cube addressCode addressEquiv)
open Alignment (zero)
open Time (dist)

noncomputable section
set_option maxRecDepth 8192

private theorem matching_profile (x y : Cube 4) (h : dist x (zero 4) = dist y (zero 4)) :
    ∃ p : Equiv.Perm (Fin 4), ∀ i, x (p i) = y i := by
  have check : ∀ a b : Cube 4, dist a (zero 4) = dist b (zero 4) →
      ∃ p : Equiv.Perm (Fin 4), ∀ i, a (p i) = b i := by decide +kernel
  exact check x y h

private theorem mask_shape {k : ℕ} (axis : Fin k → Fin k) (root : Cube k)
    (addresses : List ℕ)
    (check : ∀ v ∈ addresses, ∃ j : Fin 4, ∀ i, xor (bits k v i) (root i) =
      decide (j.val = (axis i).val)) :
    ∀ a : Cube k, addresses.contains (addressCode a) → ∃ j : Fin 4, ∀ i,
      xor (a i) (root i) = decide (j.val = (axis i).val) := by
  intro a ha
  have recode : bits k (addressCode a) = a := (addressEquiv k).apply_symm_apply a
  simpa only [recode] using check (addressCode a) (List.contains_iff_mem.mp ha)

/-- An ordinary address table with the certified puncture and its alignment data. -/
private structure PuncturedRow (k q : ℕ) where
  intact : EvenSections.Row k
  root : Fin (2^k)
  rootOne : intact.raw root = 1
  helpers : Cube k → Prop
  fills : ∀ a, Fibres.Derives k
    (Fibres.puncture (intact.raw ∘ addressCode) (addressEquiv k root)) helpers a 4
  axis : Fin k → Fin k
  axisInj : Function.Injective axis
  helperShape : ∀ a, helpers a → ∃ j : Fin 4, ∀ i,
    xor (a i) (bits k root i) = decide (j.val = (axis i).val)
  pattern : Cube 4
  weight : dist pattern (zero 4) = q
  centerShape : ∀ i : Fin k, xor (bits k intact.center i) (bits k root i) =
    if h : (axis i).val < 4 then pattern ⟨(axis i).val,h⟩ else false

private def PuncturedRow.row {k q : ℕ} (P : PuncturedRow k q) : Row k where
  initial := P.intact.raw ∘ addressCode
  root := addressEquiv k P.root
  one := by
    change P.intact.raw ((addressEquiv k).symm ((addressEquiv k) P.root)).val = 1
    rw [Equiv.symm_apply_apply]
    exact P.rootOne
  bounded a := P.intact.bounded ((addressEquiv k).symm a)
  helper := P.helpers
  certificate := P.fills

private def axis8 : Fin 8 → Fin 8 := ![0,1,2,7,4,5,6,3]
private def axis12 : Fin 12 → Fin 12 := ![4,5,6,7,0,8,9,10,1,2,3,11]

private def punctured4 : PuncturedRow 4 2 where
  intact := EvenSections.row4
  root := ⟨3,by decide⟩
  rootOne := Fibres.root4_one
  helpers a := Fibres.helpers4 (addressCode a)
  fills := Fibres.punctured4
  axis := id
  axisInj := Function.injective_id
  helperShape := Alignment.shape4
  pattern := bits 4 5
  weight := by decide +kernel
  centerShape := by
    change ∀ i : Fin 4, xor (bits 4 6 i) (bits 4 3 i) = _
    decide +kernel

private def punctured8 : PuncturedRow 8 3 where
  intact := EvenSections.row8
  root := ⟨229,by decide⟩
  rootOne := Fibres.root8_one
  helpers a := Fibres.paperHelpers8 (addressCode a)
  fills := Fibres.paperPunctured8
  axis := axis8
  axisInj := by decide +kernel
  helperShape := by
    apply mask_shape
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  pattern := bits 4 11
  weight := by decide +kernel
  centerShape := by
    change ∀ i : Fin 8, xor (bits 8 102 i) (bits 8 229 i) = _
    decide +kernel

private def punctured12 : PuncturedRow 12 2 where
  intact := EvenSections.row12
  root := ⟨785,by decide⟩
  rootOne := Fibres.paperRoot12_one
  helpers a := Fibres.paperHelpers12 (addressCode a)
  fills := Fibres.paperPunctured12
  axis := axis12
  axisInj := by decide +kernel
  helperShape := by
    apply mask_shape
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  pattern := bits 4 6
  weight := by decide +kernel
  centerShape := by
    change ∀ i : Fin 12, xor (bits 12 17 i) (bits 12 785 i) = _
    decide +kernel

private theorem PuncturedRow.bounded {k q : ℕ} (P : PuncturedRow k q)
    (base n : ℕ) (hb : base = 0 ∨ base = 6)
    (hn : k = 4 ∨ 12 ≤ k+EvenSections.dim base n)
    (M : ExteriorSections.Family (k+EvenSections.dim base n) q) :
    ∃ o : Cube (3+(k+EvenSections.dim base n)), ∃ A : Set (Cube (3+(k+EvenSections.dim base n))),
      A.ncard = m (hypercube (3+(k+EvenSections.dim base n))) 4 ∧
      (∀ v ∈ A, dist v o ≤ 8) ∧
        ∀ v, dist v o ≤ 3 → v ∈ infectIter (hypercube _) 4 A deadline := by
  let t := EvenSections.dim base n
  let D := EvenSections.family base n hb
  have h4 : 4 ≤ k := by rcases P.intact.width with rfl|rfl|rfl <;> decide
  have h12 : k ≤ 12 := by rcases P.intact.width with rfl|rfl|rfl <;> decide
  have ht : t % 6 = 0 := by
    dsimp [t]
    rw [EvenSections.dim_eq]
    rcases hb with rfl|rfl <;> omega
  have he : _root_.Even (k+t) := by
    refine ⟨(k+t)/2,?_⟩
    rcases P.intact.width with rfl|rfl|rfl <;> omega
  obtain ⟨p,hp⟩ := matching_profile _ P.pattern (M.lowWeight.trans P.weight.symm)
  obtain ⟨C⟩ := aligned_chart h4 h12 hn (bits k P.root) (bits k P.intact.center) M.center
    P.helpers M.helper M.low M.zeros M.centerZeros P.axis P.axisInj p P.helperShape (by
      intro i
      rw [P.centerShape]
      by_cases h : (P.axis i).val < 4
      · simp only [dif_pos h]
        rw [← hp ⟨(P.axis i).val,h⟩]
        congr 1
      · simp [h])
  refine ⟨Fin.append (zero 3) M.center, ?_⟩
  refine assemble P.row h12 (bits k P.intact.center) M.toFamily M.center C D.S D.zero
    (EvenSections.family_one hb) ?_ ?_ he ?_ ?_ ?_
  · intro T
    obtain ⟨u,hu,e,edge,atZero,includes,seeds⟩ :=
      EvenSections.suffix_section base n hb T
    let B := EvenSections.family base u hb
    have hbase : base ≤ 6 := by rcases hb with rfl|rfl <;> decide
    refine ⟨_,hu.trans ?_,B.S,B.zero,B.nested,B.percolates,e,edge,atZero,includes,seeds⟩
    exact Nat.add_le_add_right hbase _
  · have cost := P.intact.place_cost D ht
    rw [EvenSections.Row.place, Fibres.layout_cost] at cost
    exact cost.le
  · intro a x hx
    have h := P.intact.place_radius D (EvenSections.family_lower_radius hb)
      (EvenSections.family_radius hb) _
      (show Fin.append (EvenSections.shift (bits k P.intact.center) a) x ∈ P.intact.place D from
        ⟨a,x,hx,rfl⟩)
    rwa [← EvenSections.append_zero k t, EvenSections.dist_append,
      EvenSections.dist_shift, EvenSections.shift_zero] at h
  · exact fun p => M.localized p.1 p.2
  · exact M.section_at

private theorem odd_frame
    (families : ∀ n q : ℕ, 4 ≤ n → _root_.Even n → q = 2 ∨ q = 3 →
      Nonempty (ExteriorSections.Family n q))
    {k t : ℕ} (hk : k = 4 ∨ k = 8 ∨ k = 12) (ht : t % 6 = 0)
    (hn : k = 4 ∨ 12 ≤ k+t) :
    ∃ o : Cube (3+(k+t)), ∃ A : Set (Cube (3+(k+t))),
      A.ncard = m (hypercube (3+(k+t))) 4 ∧ (∀ v ∈ A, dist v o ≤ 8) ∧
        ∀ v, dist v o ≤ 3 → v ∈ infectIter (hypercube _) 4 A deadline := by
  obtain ⟨base,n,hb,rfl⟩ : ∃ base n, (base = 0 ∨ base = 6) ∧ t = EvenSections.dim base n := by
    by_cases h : t % 12 = 0
    · exact ⟨0,t/12,Or.inl rfl,by rw [EvenSections.dim_eq]; omega⟩
    · exact ⟨6,t/12,Or.inr rfl,by rw [EvenSections.dim_eq]; omega⟩
  let t := EvenSections.dim base n
  have h4 : 4 ≤ k+t := by rcases hk with rfl|rfl|rfl <;> omega
  have he : _root_.Even (k+t) := by
    refine ⟨(k+t)/2,?_⟩
    rcases hk with rfl|rfl|rfl <;> omega
  rcases hk with rfl|rfl|rfl
  · obtain ⟨M⟩ := families _ 2 h4 he (Or.inl rfl)
    exact punctured4.bounded base n hb hn M
  · obtain ⟨M⟩ := families _ 3 h4 he (Or.inr rfl)
    exact punctured8.bounded base n hb hn M
  · obtain ⟨M⟩ := families _ 2 h4 he (Or.inl rfl)
    exact punctured12.bounded base n hb hn M

/-- All large odd dimensions have optimal seeds in the radius-eight ball
about a centre, with a uniform deadline for infection of the radius-three ball. -/
theorem bounded_odd_with
    (families : ∀ n q : ℕ, 4 ≤ n → _root_.Even n → q = 2 ∨ q = 3 →
      Nonempty (ExteriorSections.Family n q))
    (d : ℕ) (hd : 17 ≤ d) (ho : d % 2 = 1) :
    ∃ o : Cube d, ∃ A : Set (Cube d), A.ncard = m (hypercube d) 4 ∧
      (∀ v ∈ A, dist v o ≤ 8) ∧
      ∀ v, dist v o ≤ 3 → v ∈ infectIter (hypercube d) 4 A deadline := by
  obtain ⟨k,t,hk,_,ht,h⟩ := Budget.choose_frame d hd ho
  have hn : k = 4 ∨ 12 ≤ k+t := Or.inr (by omega)
  rw [show d = 3+(k+t) by omega]
  exact odd_frame families hk ht hn

private theorem concreteBase (m q : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 5) (hq : q = 2 ∨ q = 3) :
    Nonempty (ExteriorSections.Base m q) := by
  have widths : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hq with rfl | rfl <;> rcases widths with rfl | rfl | rfl | rfl
  · exact ⟨ExteriorSections.base4q2⟩
  · exact ⟨ExteriorSections.base6q2⟩
  · exact ⟨ExteriorSections.base8q2⟩
  · exact ⟨ExteriorSections.base10q2⟩
  · exact ⟨ExteriorSections.base4q3⟩
  · exact ⟨ExteriorSections.base6q3⟩
  · exact ⟨ExteriorSections.base8q3⟩
  · exact ⟨ExteriorSections.base10q3⟩

/-- The witness for every odd dimension at least seventeen uses the paper's
three punctured rows, centered suffix recursion, and marked exterior. -/
theorem bounded_odd (d : ℕ) (hd : 17 ≤ d) (ho : d % 2 = 1) :
    ∃ o : Cube d, ∃ A : Set (Cube d), A.ncard = m (hypercube d) 4 ∧
      (∀ v ∈ A, dist v o ≤ 8) ∧
      ∀ v, dist v o ≤ 3 → v ∈ infectIter (hypercube d) 4 A deadline := by
  exact bounded_odd_with
    (fun n q hn he hq => ⟨ExteriorSections.familyOfBases n q hn he
      (fun m hm hm' => (concreteBase m q hm hm' hq).some)⟩) d hd ho

end
end Hypercube.OddSections
