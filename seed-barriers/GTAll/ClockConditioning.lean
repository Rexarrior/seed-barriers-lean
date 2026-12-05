import GTAll.ClockMatching

namespace GTAll.Clocks

open MeasureTheory Finset Set GTAll.Pairing

/-- A complete ordered list of pairs determines at most one perfect mate function. -/
theorem mate_unique {n : ℕ} {s : List (Fin n × Fin n)} (full : ∀ i,i∈endpoints s)
    {f g : Fin n → Fin n} (sf : Mate univ f) (sg : Mate univ g)
    (hf : ∀ e∈s,f e.1=e.2) (hg : ∀ e∈s,g e.1=e.2) : f=g := by
  funext i
  obtain ⟨⟨r,w⟩,he,hi⟩ := List.mem_flatMap.mp (full i)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  have ef : f r=w := hf (r,w) he
  have eg : g r=w := hg (r,w) he
  rcases hi with rfl|rfl
  · exact ef.trans eg.symm
  · calc f _ = r := (congrArg f ef.symm).trans (sf.reverse r (mem_univ _))
         _ = g _ := ((congrArg g eg.symm).trans (sg.reverse r (mem_univ _))).symm

theorem mate_event_measurable {n : ℕ} {σ : Type*}
    (reserve : σ → Finset (Fin n) → Fin n) (update : σ → Fin n → Fin n → σ)
    (k : ℕ) (h : σ) (f : Fin n → Fin n) :
    MeasurableSet {w : Fin n → ℝ | ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2} := by
  classical
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter (fun p =>
    ∀ e∈schedule reserve update k h (priorityList p),f e.1=e.2)
  have eq : {w : Fin n → ℝ | ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}=⋃ p∈T,rankCell p := by
    ext w
    simp only [mem_iUnion,rankCell,mem_setOf_eq,exists_prop]
    constructor
    · intro good; exact ⟨Tuple.sort w,mem_filter.mpr ⟨mem_univ _,good⟩,rfl⟩
    · rintro ⟨p,hp,eq⟩; subst p; exact (mem_filter.mp hp).2
  rw [eq]; exact Finset.measurableSet_biUnion _ (fun p _ => rank_cell_measurable p)

/-- Any family of permitted perfect matchings has the same probability for every
    fixed initial state. In particular this applies to simplicity for a fixed owner map. -/
theorem matching_event_probability {n : ℕ} {σ : Type*}
    (reserve : σ → Finset (Fin n) → Fin n) (update : σ → Fin n → Fin n → σ)
    (valid : ∀ h S,S.Nonempty → reserve h S∈S) (k : ℕ) (h : σ)
    (B : Finset (Fin n → Fin n)) (even : n=2*k) (mates : ∀ f∈B,Mate univ f) :
    let E := fun f => {w : Fin n → ℝ | ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}
    (Measure.pi (fun _ : Fin n => lifetime)).real (⋃ f∈B,E f)=
      B.card*((Nat.doubleFactorial (2*k):ℝ)/n.factorial) := by
  classical
  dsimp only
  let E := fun f : Fin n → Fin n => {w : Fin n → ℝ |
    ∀ e∈schedule reserve update k h (priorityList (Tuple.sort w)),f e.1=e.2}
  have dis : (↑B : Set (Fin n → Fin n)).PairwiseDisjoint E := by
    intro f hf g hg ne
    apply Set.disjoint_left.mpr
    intro w wf wg
    let L := priorityList (Tuple.sort w)
    have lp : L∈orders univ := by rw [←list_orders]; exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨nd,base⟩ := mem_orders.mp lp
    have len : L.length=2*k := by
      rw [←List.toFinset_card_of_nodup nd,base,card_univ,Fintype.card_fin,even]
    have perm := schedule_complete reserve update valid k h L nd len
    apply ne
    exact mate_unique (fun i => perm.mem_iff.mpr (by rw [←List.mem_toFinset,base]; exact mem_univ _))
      (mates f hf) (mates g hg) wf wg
  rw [measureReal_biUnion_finset dis (fun f _ => mate_event_measurable reserve update k h f)]
  calc _ = ∑ _f∈B,(Nat.doubleFactorial (2*k):ℝ)/n.factorial := by
             apply sum_congr rfl; intro f hf; exact physical_pairing_probability reserve update valid k h f even (mates f hf)
       _ = _ := by simp

end GTAll.Clocks
