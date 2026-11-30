import GTAll.Addresses
import GTAll.Extinction

namespace GTAll.Marks
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
abbrev Cell (n : ℕ) (V : Type*) := Fin n × V
abbrev Address (n : ℕ) (V : Type*) := Sym2 V ⊕ Cell n V

def count (x : Cell n V → Bool) (t : ℕ) (v : V) : ℕ :=
  (univ.filter (fun i : Fin n => i.val < t ∧ x (i,v) = true)).card

def active (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool) (t : ℕ) : Finset V :=
  S ∪ univ.filter (fun v => R v ≤ count x t v)

noncomputable def pick (C : Finset V) : Option V :=
  if h : C.Nonempty then some h.choose else none

omit [Fintype V] [DecidableEq V] in

theorem pick_mem {C : Finset V} {v : V} (h : pick C = some v) : v ∈ C := by
  classical
  unfold pick at h
  split at h
  · rename_i hn
    simpa [Option.some.inj h] using hn.choose_spec
  · contradiction

omit [Fintype V] [DecidableEq V] in

theorem pick_none (C : Finset V) : pick C = none ↔ C = ∅ := by
  classical
  by_cases h : C.Nonempty
  · simp [pick, h, h.ne_empty]
  · simp [pick, h, not_nonempty_iff_eq_empty.mp h]

def insertChoice (U : Finset V) : Option V → Finset V
  | none => U
  | some v => insert v U

noncomputable def used (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool) : ℕ → Finset V
  | 0 => ∅
  | t+1 => let U := used S R x t
           insertChoice U (pick (active S R x t \ U))

noncomputable def source (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool) (t : ℕ) :=
  pick (active S R x t \ used S R x t)

noncomputable def addr (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool)
    (c : Cell n V) : Address n V :=
  match source S R x c.1.val with
  | none => Sum.inr c
  | some v => if c.2 ∉ used S R x c.1.val ∧ v ≠ c.2 then Sum.inl s(v,c.2) else Sum.inr c

omit [Fintype V] [DecidableEq V] in

theorem count_past (x y : Cell n V → Bool) (t : ℕ)
    (h : ∀ c : Cell n V, c.1.val < t → x c = y c) (v : V) : count x t v = count y t v := by
  unfold count
  apply congrArg card
  ext i
  by_cases hi : i.val < t
  · simp [hi, h (i,v) hi]
  · simp [hi]

theorem used_past (S : Finset V) (R : V → ℕ) (x y : Cell n V → Bool) (t : ℕ)
    (h : ∀ c : Cell n V, c.1.val < t → x c = y c) : used S R x t = used S R y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' (c : Cell n V) (hc : c.1.val < t) := h c (by omega)
    simp only [used, ih h', active, count_past x y t h']

theorem addr_causal (S : Finset V) (R : V → ℕ) :
    Causal (fun c : Cell n V => c.1.val) (addr S R) := by
  intro x y i h
  simp only [addr, source, used_past S R x y i.1.val h, active, count_past x y i.1.val h]

theorem used_mono (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool) : Monotone (used S R x) := by
  apply monotone_nat_of_le_succ
  intro t
  change used S R x t ⊆ insertChoice _ (source S R x t)
  cases source S R x t with
  | none => exact Subset.rfl
  | some v => exact subset_insert _ _

theorem source_before (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool)
    {t u : ℕ} (htu : t < u) {v : V} (h : source S R x t = some v) : v ∈ used S R x u := by
  apply used_mono S R x htu
  change v ∈ insertChoice _ (source S R x t)
  rw [h]
  exact mem_insert_self _ _

theorem addr_fresh (S : Finset V) (R : V → ℕ) (x : Cell n V → Bool) :
    Function.Injective (addr S R x) := by
  have classified (i : Cell n V) : addr S R x i = Sum.inr i ∨
      ∃ v, source S R x i.1.val = some v ∧ i.2 ∉ used S R x i.1.val ∧
        addr S R x i = Sum.inl s(v,i.2) := by
    unfold addr
    split
    · exact Or.inl rfl
    · rename_i v h
      split
      · rename_i hg
        exact Or.inr ⟨v,h,hg.1,rfl⟩
      · exact Or.inl rfl
  intro i j eqA
  rcases classified i with hi | ⟨v,hv,_,hi⟩ <;>
    rcases classified j with hj | ⟨w,hw,_,hj⟩ <;> rw [hi,hj] at eqA
  · exact Sum.inr.inj eqA
  · contradiction
  · contradiction
  · rename_i hui huj
    have hvNew := (mem_sdiff.mp (pick_mem hv)).2
    have hwNew := (mem_sdiff.mp (pick_mem hw)).2
    have he := Sym2.eq_iff.mp (Sum.inl.inj eqA)
    rcases lt_trichotomy i.1.val j.1.val with ht | ht | ht
    · have old := source_before S R x ht hv
      rcases he with ⟨rfl,_⟩ | ⟨eqv,_⟩
      · exact (hwNew old).elim
      · exact (huj (eqv ▸ old)).elim
    · have hfst : i.1 = j.1 := Fin.ext ht
      have hvw : v = w := Option.some.inj (hv.symm.trans (ht.symm ▸ hw))
      apply Prod.ext hfst
      rcases he with ⟨_,h⟩ | ⟨h,k⟩
      · exact h
      · exact k.trans (hvw.symm.trans h)
    · have old := source_before S R x ht hw
      rcases he with ⟨rfl,_⟩ | ⟨_,eqv⟩
      · exact (hvNew old).elim
      · exact (hui (eqv.symm ▸ old)).elim

noncomputable def latent (S : Finset V) (R : V → ℕ) (ω : Address n V → Bool) :=
  replay (fun c : Cell n V => c.1.val) (addr S R) ω n

/-- For each fixed seed and threshold assignment: use original graph bits
    for previously unused unordered pairs, independent filler bits otherwise.
    The entire (also post-stopping) array has the iid Bernoulli product law. -/
theorem latent_product (S : Finset V) (R : V → ℕ) (μ : MeasureTheory.Measure Bool)
    [MeasureTheory.IsProbabilityMeasure μ] :
    (MeasureTheory.Measure.pi (fun _ : Address n V => μ)).map (latent S R) =
      MeasureTheory.Measure.pi (fun _ : Cell n V => μ) :=
  replay_product μ _ _ (addr_causal S R) (addr_fresh S R) n (fun c => c.1.isLt)

end GTAll.Marks
