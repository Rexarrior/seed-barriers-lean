import GTAll.DeadlineConditionalGaps

namespace GTAll.Clocks
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
open Classical

/-- A deterministic discrete service policy. A nonterminal node names
all waiting labels, and selects its next state from the winning label.
An early stop can encode exhaustion, a cap, or the target rank. -/
inductive CalendarPolicy : ℕ → Type where
  | stop (n : ℕ) : CalendarPolicy n
  | race {n : ℕ} (active : Finset (Fin (n+1))) (live : active.Nonempty)
      (after : active → CalendarPolicy n) : CalendarPolicy (n+1)

def CalendarPolicy.Leaf {n : ℕ} (p : CalendarPolicy n) : Type :=
  CalendarPolicy.rec (motive:=fun _ _ => Type) (fun _ => Unit) (fun A _ _ ih => (j : A) × ih j) p

noncomputable instance policyLeafFintype {n : ℕ} (p : CalendarPolicy n) : Fintype p.Leaf := by
  induction p with
  | stop => exact inferInstanceAs (Fintype Unit)
  | race A _ next ih =>
    letI (j : A) := ih j
    exact inferInstanceAs (Fintype ((j : A) × (next j).Leaf))

def raceRivals {n : ℕ} (A : Finset (Fin (n+1))) (j : Fin (n+1)) : Finset (Fin n) :=
  univ.filter fun i => j.succAbove i∈A

noncomputable def CalendarPolicy.branch {n : ℕ} (p : CalendarPolicy n) : p.Leaf → (h : ℕ) × CalendarBranch n h :=
  CalendarPolicy.rec (motive:=fun n p => p.Leaf → (h : ℕ) × CalendarBranch n h)
    (fun n _ => ⟨0,.stop n⟩) (fun A _ _ ih l => ⟨(ih l.1 l.2).1+1,
      .step l.1.val (raceRivals A l.1.val) (ih l.1 l.2).2⟩) p

private theorem rivals_card {n : ℕ} (A : Finset (Fin (n+1))) (j : A) :
    (raceRivals A j.val).card+1=A.card := by
  have eq : (raceRivals A j.val).map j.val.succAboveEmb=A.erase j.val := by
    ext u
    constructor
    · intro hu
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      exact mem_erase.mpr ⟨Fin.succAbove_ne _ _,(mem_filter.mp hi).2⟩
    · intro hu
      obtain ⟨neq,mem⟩ := mem_erase.mp hu
      obtain ⟨i,eq⟩ := Fin.exists_succAbove_eq neq
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq ▸ mem⟩,eq⟩
  have size := congrArg Finset.card eq
  rw [card_map] at size
  rw [size,card_erase_add_one j.property]

/-- The branch masses sum to one even when the next eligible set and
the depth of stopping vary with the previous winners. -/
theorem calendar_policy_weights {n : ℕ} (p : CalendarPolicy n) :
    ∑ l : p.Leaf,(p.branch l).2.weight=1 := by
  induction p with
  | stop => change (∑ _ : Unit,(1:ℝ≥0∞))=1; simp
  | @race n A live next ih =>
    change (∑ l : (j : A) × (next j).Leaf,
      ENNReal.ofReal (((raceRivals A l.1.val).card:ℝ)+1)⁻¹*((next l.1).branch l.2).2.weight)=1
    rw [Fintype.sum_sigma]
    simp only [←mul_sum,ih,mul_one,←Nat.cast_add_one,rivals_card]
    have pos : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr live
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul pos.le,mul_inv_cancel₀ pos.ne',ENNReal.ofReal_one]

/-- Distinct leaves describe incompatible strict winner histories.
Whenever two histories first differ, both proposed winners were alive. -/
theorem calendar_policy_disjoint {n : ℕ} (p : CalendarPolicy n) (l k : p.Leaf) (ne : l≠k) :
    Disjoint (p.branch l).2.occurs (p.branch k).2.occurs := by
  induction p with
  | stop => exact (ne (@Subsingleton.elim Unit _ l k)).elim
  | @race n A live next ih =>
    obtain ⟨i,l⟩ := l
    obtain ⟨j,k⟩ := k
    apply Set.disjoint_left.mpr
    intro w hl hk
    by_cases ij : i=j
    · subst j
      have diff : l≠k := fun eq => ne (eq ▸ rfl)
      exact Set.disjoint_left.mp (ih i l k diff) hl.2.2 hk.2.2
    · have neq : i.val≠j.val := fun eq => ij (Subtype.ext eq)
      obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (Ne.symm neq)
      obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq neq
      have hlt := hl.2.1 a (mem_filter.mpr ⟨mem_univ _,ha ▸ j.property⟩)
      have hgt := hk.2.1 b (mem_filter.mpr ⟨mem_univ _,hb ▸ i.property⟩)
      rw [ha] at hlt; rw [hb] at hgt
      exact (lt_asymm hlt hgt)

/-- Almost every duration vector belongs to exactly one leaf of a
discrete service policy, including policies with premature stops. -/
theorem calendar_policy_partition {n : ℕ} (p : CalendarPolicy n) :
    ∀ᵐ d ∂clockProduct n,∃! l : p.Leaf,d∈(p.branch l).2.occurs := by
  let cell (l : p.Leaf) := (p.branch l).2.occurs
  have meas (l) : MeasurableSet (cell l) := calendar_rect_measurable _ _ (fun _ => MeasurableSet.univ)
  have disj : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j ne; exact calendar_policy_disjoint p i j ne
  have prob (l) : clockProduct n (cell l)=(p.branch l).2.weight := by
    simpa only [cell,CalendarBranch.occurs,measure_univ,prod_const_one,mul_one] using
      calendar_branch_rectangle (p.branch l).2 (fun _ => univ) (fun _ => MeasurableSet.univ)
  have all : (⋃ l,cell l)∈ae (clockProduct n) := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion meas)).mpr
    rw [measure_iUnion disj meas,tsum_fintype]
    simpa only [prob] using calendar_policy_weights p
  filter_upwards [all] with d hd
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hd
  exact ⟨l,hl,fun j hj => by by_contra ne; exact Set.disjoint_left.mp (disj ne) hj hl⟩

end GTAll.Clocks
