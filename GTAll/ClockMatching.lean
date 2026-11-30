import GTAll.ClockOrderLaw

namespace GTAll.Clocks

open MeasureTheory Finset Set GTAll.Pairing

def priorityList {n : ℕ} (p : Equiv.Perm (Fin n)) := List.ofFn p

theorem list_injective (n : ℕ) : Function.Injective (priorityList (n:=n)) := by
  intro p q eq
  exact Equiv.ext (congrFun (List.ofFn_injective eq))

theorem list_orders (n : ℕ) :
    (univ : Finset (Equiv.Perm (Fin n))).image priorityList=orders (univ : Finset (Fin n)) := by
  apply Finset.eq_of_subset_of_card_le
  · intro l hl
    obtain ⟨p,_,rfl⟩ := mem_image.mp hl
    apply mem_orders.mpr
    refine ⟨List.nodup_ofFn.mpr p.injective,?_⟩
    ext x
    simpa [priorityList,List.mem_ofFn] using p.surjective x
  · rw [card_image_of_injective _ (list_injective n),orders_card]
    simp [Fintype.card_perm]

theorem clock_orders_probability (n : ℕ) (A : Finset (List (Fin n))) (hA : A⊆orders univ) :
    (Measure.pi (fun _ : Fin n => lifetime)).real {w | priorityList (Tuple.sort w)∈A}=
      A.card/(n.factorial:ℝ) := by
  classical
  let P := Measure.pi (fun _ : Fin n => lifetime)
  let U := (univ : Finset (Equiv.Perm (Fin n))).filter (fun p => priorityList p∈A)
  have image : U.image priorityList=A := by
    ext l; constructor
    · rintro hl
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
      exact (mem_filter.mp hq).2
    · intro h
      have incl := hA h
      rw [←list_orders] at incl
      obtain ⟨q,_,rfl⟩ := mem_image.mp incl
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have cardU : U.card=A.card := by rw [←image,card_image_of_injective _ (list_injective n)]
  have sum := sum_measureReal_preimage_singleton (μ:=P) (f:=Tuple.sort) U (fun q _ => rank_cell_measurable q)
  have event : (Tuple.sort (α:=ℝ)) ⁻¹' (↑U : Set (Equiv.Perm (Fin n)))={w | priorityList (Tuple.sort w)∈A} := by
    ext w; simp [U]
  rw [event] at sum
  rw [←sum]
  change (∑ q∈U,P.real (rankCell q))=_
  dsimp only [P]
  simp_rw [rank_probability]
  simp [cardU,div_eq_mul_inv]

/-- On the actual space of independent rate-one times, sort all the original clocks.
    Reserve adaptively using the history and the set of remaining ends and take the
    earliest unreserved partner. The output is uniform for each fixed initial state. -/
theorem physical_pairing_probability {n : ℕ} {σ : Type*}
    (reserve : σ → Finset (Fin n) → Fin n) (update : σ → Fin n → Fin n → σ)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ) (h : σ)
    (f : Fin n → Fin n) (even : n=2*k) (mate : Mate univ f) :
    (Measure.pi (fun _ : Fin n => lifetime)).real
        {w | ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2} =
      (Nat.doubleFactorial (2*k):ℝ)/n.factorial := by
  classical
  let A := compatible reserve update k h univ f
  have good (w : Fin n → ℝ) : priorityList (Tuple.sort w)∈orders univ := by
    rw [←list_orders]; exact mem_image_of_mem _ (mem_univ _)
  have evt : {w : Fin n → ℝ | ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}=
      {w | priorityList (Tuple.sort w)∈A} := by
    ext w; simp [A,compatible,good]
  have incl : A⊆orders univ := by
    intro l hl
    simp only [A,compatible,mem_filter] at hl
    exact hl.1
  rw [evt,clock_orders_probability n A incl,
    uniform_completion reserve update valid k h _ _ (by simpa using even) mate]

end GTAll.Clocks
