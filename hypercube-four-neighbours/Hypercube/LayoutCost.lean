import Hypercube.FibreLabels12

namespace Hypercube.Fibres

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k t : ℕ}
variable (F : Frame k t G) (S : ℕ → Set (Cube t))

omit [Fintype V] in
theorem layout_root_mem (label : Cube k → ℕ) (r : Cube k) {s : Cube t}
    (one : label r = 1) (single : S 1 = {s}) :
    F.site (r,s) ∈ layout F S label :=
  ⟨r,s,by simp [one,single],rfl⟩

omit [Fintype V] in
/-- Identify the unique suffix to delete using only the cardinality of level one. -/
theorem layout_puncture_singleton (label : Cube k → ℕ) (r : Cube k)
    (one : label r = 1) (empty : S 0 = ∅) (hS : (S 1).ncard = 1) :
    ∃ s, S 1 = {s} ∧ F.site (r,s) ∈ layout F S label ∧
      layout F S (puncture label r) = layout F S label \ {F.site (r,s)} := by
  obtain ⟨s,hs⟩ := Set.ncard_eq_one.mp hS
  exact ⟨s,hs,layout_root_mem F S label r one hs,puncture_layout F S empty s hs label r one⟩

/-- Count a table of numerical address labels in any embedded frame. -/
theorem layout_table_ncard (label : ℕ → ℕ) :
    (layout F S (label ∘ addressCode)).ncard =
      ∑ a ∈ Finset.range (2^k), (S (label a)).ncard := by
  rw [layout_cost, ← (addressEquiv k).sum_comp]
  simpa [Function.comp_def,addressCode] using
    (Fin.sum_univ_eq_sum_range (fun a => (S (label a)).ncard) (2^k))

private theorem sum_rawLabel (n : ℕ) (g₁ g₂ g₃ g₄ : List ℕ) (c : ℕ → ℕ)
    (hz : c 0 = 0)
    (valid : ∀ p ∈ [(g₁,1),(g₂,2),(g₃,3),(g₄,4)],
      ∀ a ∈ p.1, a < n ∧ rawLabel g₁ g₂ g₃ g₄ a = p.2) :
    ∑ a ∈ Finset.range n, c (rawLabel g₁ g₂ g₃ g₄ a) =
      g₁.toFinset.card * c 1 + g₂.toFinset.card * c 2 +
      g₃.toFinset.card * c 3 + g₄.toFinset.card * c 4 := by
  let L := rawLabel g₁ g₂ g₃ g₄
  have v₁ := valid (g₁,1) (by simp)
  have v₂ := valid (g₂,2) (by simp)
  have v₃ := valid (g₃,3) (by simp)
  have v₄ := valid (g₄,4) (by simp)
  have term (a : ℕ) : c (L a) =
      (if a ∈ g₁ then c 1 else 0) + (if a ∈ g₂ then c 2 else 0) +
      (if a ∈ g₃ then c 3 else 0) + (if a ∈ g₄ then c 4 else 0) := by
    have h₁ : a ∈ g₁ → L a = 1 := fun h => (v₁ a h).2
    have h₂ : a ∈ g₂ → L a = 2 := fun h => (v₂ a h).2
    have h₃ : a ∈ g₃ → L a = 3 := fun h => (v₃ a h).2
    have h₄ : a ∈ g₄ → L a = 4 := fun h => (v₄ a h).2
    by_cases e₁ : a ∈ g₁ <;> by_cases e₂ : a ∈ g₂ <;>
      by_cases e₃ : a ∈ g₃ <;> by_cases e₄ : a ∈ g₄ <;>
      simp only [e₁,e₂,e₃,e₄,if_true,if_false,zero_add,add_zero]
    all_goals try have hl₁ := h₁ e₁
    all_goals try have hl₂ := h₂ e₂
    all_goals try have hl₃ := h₃ e₃
    all_goals try have hl₄ := h₄ e₄
    all_goals first | omega | exact congrArg c (by assumption) | simp [L,rawLabel,e₁,e₂,e₃,e₄,hz]
  have sumList (g : List ℕ) (v : ℕ) (h : ∀ a ∈ g, a < n) :
      ∑ a ∈ Finset.range n, (if a ∈ g then v else 0) = g.toFinset.card * v := by
    have eq : (Finset.range n).filter (fun a => a ∈ g) = g.toFinset := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset]
      exact ⟨And.right,fun ha => ⟨h a ha,ha⟩⟩
    rw [← Finset.sum_filter,eq]
    simp
  change (∑ a ∈ Finset.range n, c (L a)) = _
  simp only [term, Finset.sum_add_distrib]
  rw [sumList _ _ (fun a ha => (v₁ a ha).1),sumList _ _ (fun a ha => (v₂ a ha).1),
      sumList _ _ (fun a ha => (v₃ a ha).1),sumList _ _ (fun a ha => (v₄ a ha).1)]


/-- Multiplicities of the level sets of the 4-coordinate table. -/
theorem layout4_cost (F : Frame 4 t G) (empty : S 0 = ∅) :
    (layout F S (initial4 ∘ addressCode)).ncard =
      (S 4).ncard + 3 * (S 3).ncard + 3 * (S 2).ncard + 1 * (S 1).ncard := by
  rw [layout_table_ncard]
  unfold initial4
  rw [sum_rawLabel _ _ _ _ _ (fun j => (S j).ncard) (by simp [empty]) (by decide +kernel)]
  change 1 * (S 1).ncard + 3 * (S 2).ncard + 3 * (S 3).ncard + 1 * (S 4).ncard = _
  omega

/-- Multiplicities of the level sets of the 8-coordinate table. -/
theorem layout8_cost (F : Frame 8 t G) (empty : S 0 = ∅) :
    (layout F S (initial8 ∘ addressCode)).ncard =
      (S 4).ncard + 6 * (S 3).ncard + 14 * (S 2).ncard + 14 * (S 1).ncard := by
  rw [layout_table_ncard]
  unfold initial8
  rw [sum_rawLabel _ _ _ _ _ (fun j => (S j).ncard) (by simp [empty]) (by decide +kernel)]
  change 14 * (S 1).ncard + 14 * (S 2).ncard + 6 * (S 3).ncard + 1 * (S 4).ncard = _
  omega

/-- Multiplicities of the level sets of the 12-coordinate table. -/
theorem layout12_cost (F : Frame 12 t G) (empty : S 0 = ∅) :
    (layout F S (initial12 ∘ addressCode)).ncard =
      (S 4).ncard + 9 * (S 3).ncard + 33 * (S 2).ncard + 55 * (S 1).ncard := by
  rw [layout_table_ncard]
  unfold initial12
  rw [sum_rawLabel _ _ _ _ _ (fun j => (S j).ncard) (by simp [empty]) (by decide +kernel)]
  change 55 * (S 1).ncard + 33 * (S 2).ncard + 9 * (S 3).ncard + 1 * (S 4).ncard = _
  omega

end Hypercube.Fibres
