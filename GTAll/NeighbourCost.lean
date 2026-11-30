import GTAll.DefectCounting

namespace GTAll.Enumeration
open Finset
open scoped Classical
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E]

theorem local_cost (owner : E → V) {Δ : ℕ} (cap : ∀ x,(ports owner x).card≤Δ) (Np : 0<Fintype.card E)
    (i : DefectIndex E) :
    (∑ j∈nearDefects owner i,defectCost owner j)≤(16*Δ+64*(Δ:ℝ)^2)/(Fintype.card E:ℝ) := by
  classical
  let s := ends i
  let A := s.biUnion (atPort owner)
  let B := s.biUnion (atTwins owner)
  have size : s.card≤4 := by
    rcases i with ⟨x,y⟩|⟨⟨x,u⟩,⟨y,v⟩⟩
    · exact card_le_two.trans (by decide)
    · exact card_le_four
  have pools := (pool_sizes owner cap).2
  have ca : A.card≤4*(2*Δ) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun x (_ : x∈s) => (pools x).1)).trans
    simpa using Nat.mul_le_mul_right (2*Δ) size
  have cb : B.card≤4*(4*Fintype.card E*Δ^2) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun x (_ : x∈s) => (pools x).2)).trans
    simpa using Nat.mul_le_mul_right (4*Fintype.card E*Δ^2) size
  have cover (j) (hj : j∈nearDefects owner i) (h : admissible owner j) : j∈A.disjSum B := by
    have ndis := (mem_filter.mp hj).2.2
    rw [Finset.not_disjoint_iff] at ndis
    obtain ⟨z,hz,touch⟩ := ndis
    rcases j with ⟨x,y⟩|⟨⟨x,u⟩,⟨y,v⟩⟩
    · apply inl_mem_disjSum.mpr
      refine mem_biUnion.mpr ⟨z,hz,(at_iff owner _ _ _).mpr ⟨h.2,?_⟩⟩
      simpa [ends,eq_comm] using touch
    · apply inr_mem_disjSum.mpr
      obtain ⟨_,_,a,b,_⟩ := h
      refine mem_biUnion.mpr ⟨z,hz,?_⟩
      simp only [ends,mem_insert,mem_singleton] at touch
      rcases touch with rfl|rfl|rfl|rfl
      · exact mem_union_left _ (mem_product.mpr ⟨(at_iff _ _ _ _).mpr ⟨a,Or.inl rfl⟩,(pair_iff _ _ _).mpr b⟩)
      · exact mem_union_left _ (mem_product.mpr ⟨(at_iff _ _ _ _).mpr ⟨a,Or.inr rfl⟩,(pair_iff _ _ _).mpr b⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨(pair_iff _ _ _).mpr a,(at_iff _ _ _ _).mpr ⟨b,Or.inl rfl⟩⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨(pair_iff _ _ _).mpr a,(at_iff _ _ _ _).mpr ⟨b,Or.inr rfl⟩⟩)
  have p : 0<(Fintype.card E:ℝ) := by exact_mod_cast Np
  have ra : (A.card:ℝ)≤4*(2*Δ) := by exact_mod_cast ca
  have rb : (B.card:ℝ)≤4*(4*Fintype.card E*Δ^2) := by exact_mod_cast cb
  apply (cost_by_pools owner _ A B cover).trans
  convert add_le_add (mul_le_mul_of_nonneg_right ra (by positivity : 0≤2/(Fintype.card E:ℝ)))
    (mul_le_mul_of_nonneg_right rb (by positivity : 0≤4/(Fintype.card E:ℝ)^2)) using 1; field_simp; ring

end GTAll.Enumeration
