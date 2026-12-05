import PrescribedFace.Basic
import Hypercube.Small
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! The healthy vertices of an unhit obstruction remain healthy at every time.
This generalizes the five-cube barrier argument to dimension d and threshold r. -/
namespace Hypercube
namespace PrescribedFace.Barrier
def valid (d r : ℕ) (c : BitVec (2^d)) : Bool :=
  c != 0 && (List.range (2^d)).all fun x =>
    !(c.getLsbD x) || decide (((List.range d).filter (fun i => !(c.getLsbD (x ^^^ 2^i)))).length < r)

variable {d r : ℕ}

noncomputable def flags (A : Set (Vertex d)) : List Bool := by
  classical
  exact (List.range (2^d)).map (fun i => decide (bits d i ∈ A))

noncomputable def pack (A : Set (Vertex d)) : BitVec (2^d) :=
  (BitVec.ofBoolListLE (flags A)).cast (by simp [flags])

theorem pack_spec (A : Set (Vertex d)) (x : ℕ) (hx : x < 2^d) :
    (pack A).getLsbD x = true ↔ bits d x ∈ A := by
  classical
  change (BitVec.ofBoolListLE (flags A)).getLsbD x = true ↔ _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show x < (flags A).length by simpa [flags] using hx)]
  simp [flags]

private theorem pop_list (bs : List Bool) :
    (BitVec.ofBoolListLE bs).cpop.toNat = (bs.filter id).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [BitVec.ofBoolListLE, BitVec.toNat_cpop_concat]
    cases b <;> simp [ih, Nat.add_comm]

theorem pack_card (A : Set (Vertex d)) : (pack A).cpop.toNat ≤ A.ncard := by
  classical
  let L := (List.range (2^d)).filter (fun x => decide (bits d x ∈ A))
  have hl : (pack A).cpop.toNat = L.length := by
    rw [pack, BitVec.cpop_cast, BitVec.toNat_cast]
    rw [pop_list]
    simp [flags,L,List.filter_map]
  have hn : L.Nodup := List.nodup_range.filter _
  let T := L.toFinset.image (bits d)
  have he : T.card = L.length := by
    rw [Finset.card_image_of_injOn,List.toFinset_card_of_nodup hn]
    intro a ha b hb hh
    exact bits_inj (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)
      (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).1) hh
  rw [hl,← he, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite A)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2

/-- All occupied bits of a valid mask have fewer than r exits. -/
theorem hits (A : Set (Vertex d)) (h : Percolates (hypercube d) r A)
    (b : BitVec (2^d)) (ok : valid d r b = true) : (pack A &&& b != 0) = true := by
  classical
  by_contra hn
  have hd : pack A &&& b = 0 := by simpa using hn
  have hvalid := Bool.and_eq_true_iff.mp ok
  have hex : ∃ i : Fin (2^d), b.getLsbD i.val = true := by
    by_contra! hno
    have hz : b = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simpa using hno ⟨i,hi⟩
    simp [hz] at hvalid
  obtain ⟨i,hi⟩ := hex
  have inv (n : ℕ) (x : ℕ) (hx : x < 2^d) (hb : b.getLsbD x = true) :
      bits d x ∉ infectIter (hypercube d) r A n := by
    induction n generalizing x with
    | zero =>
      intro hxA
      have hh := congrArg (fun c : BitVec (2^d) => c.getLsbD x) hd
      have ht := (pack_spec A x hx).2 hxA
      simp [BitVec.getLsbD_and, hb] at hh
      exact Bool.noConfusion (hh.symm.trans ht)
    | succ n ih =>
      rintro (ho|ho)
      · exact ih x hx hb ho
      · let dirs := (List.range d).filter (fun j => !(b.getLsbD (x ^^^ 2^j)))
        have hlt : dirs.length < r := by
          have hv := List.all_eq_true.mp hvalid.2 x (List.mem_range.mpr hx)
          simpa [dirs,hb] using hv
        let avail := dirs.toFinset.image (fun j => bits d (x ^^^ 2^j))
        have hsub : (hypercube d).neighborSet (bits d x) ∩ infectIter (hypercube d) r A n ⊆ (avail : Set (Vertex d)) := by
          rintro w ⟨hw,ha⟩
          obtain ⟨j,rfl⟩ := neighbor_flip hw
          rw [flip_bits] at ha ⊢
          refine Finset.mem_image.mpr ⟨j,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,?_⟩),rfl⟩
          have hbound : x ^^^ 2^j.val < 2^d := Nat.xor_lt_two_pow (n := d) hx
            (Nat.pow_lt_pow_right (by decide) j.isLt)
          cases he : b.getLsbD (x ^^^ 2^j.val) with
          | false => rfl
          | true => exact (ih _ hbound he ha).elim
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hle
        have hcard : avail.card ≤ dirs.length := Finset.card_image_le.trans (List.toFinset_card_le dirs)
        change r ≤ ((hypercube d).neighborSet (bits d x) ∩ infectIter (hypercube d) r A n).ncard at ho
        omega
  obtain ⟨n,hn⟩ := h (bits d i)
  exact inv n _ i.isLt hi hn

end PrescribedFace.Barrier
end Hypercube
