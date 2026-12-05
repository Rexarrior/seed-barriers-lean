import GTAll.RawConditioning

namespace GTAll.Enumeration
open scoped Classical
open GTAll.Clocks MeasureTheory Finset GTAll.ClockQueue
set_option autoImplicit false

/-- Exact reconstruction of calendar-time censoring from cumulative waiting
    gaps, including a service on the right endpoint of the time interval. -/
theorem serviced_pairs {E : Type*} (w : E → ℝ) (p : List (E × E)) (g : ℕ → ℝ) (j : ℕ) (u h : ℝ)
    (waits : ∀ i : Fin p.length,((withGaps w u p).map Prod.snd)[i.val]?=some (g (j+i.val))) :
    p.take (served g p.length j (h-u))=p.takeWhile (fun e => decide (w e.2≤h)) := by
  induction p generalizing j u with
  | nil => rfl
  | cons x p ih =>
    have first : w x.2-u=g j := by simpa [withGaps] using waits ⟨0,by simp⟩
    have tail : ∀ i : Fin p.length,((withGaps w (w x.2) p).map Prod.snd)[i.val]?=some (g ((j+1)+i.val)) := by
      intro i; simpa [withGaps,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using waits i.succ
    by_cases hx : w x.2≤h
    · have ok : g j≤h-u := by linarith
      have shift : h-u-g j=h-w x.2 := by linarith
      simp only [List.length_cons,served,if_pos ok,shift,Nat.one_add,List.take_succ_cons,
        List.takeWhile_cons,decide_eq_true_eq,if_pos hx]
      rw [ih _ _ tail]
    · have no : ¬g j≤h-u := by linarith
      simp [served,no,hx]

noncomputable def innovationGap {k : ℕ} (g : Fin k → ℝ) (j : ℕ) : ℝ :=
  if hj : j<k then g ⟨j,hj⟩/((endCount k:ℝ)-1-2*(j:ℝ)) else 0

/-- Full raw chronological history through h from the iid gap data and the
    adaptive graph reveal. It holds for every h on one almost-sure event. -/
theorem raw_observed_horizon {k : ℕ} [Nonempty (Fin (endCount k))]
    {V : Type*} [Fintype V] [DecidableEq V] (owner : Fin (endCount k) → V) (R : V → ℕ) (s : Finset V)
    [MeasurableSpace (Perfect (Fin (endCount k)))] [DiscreteMeasurableSpace (Perfect (Fin (endCount k)))]
    [Nonempty (Perfect (Fin (endCount k)))] :
    ∃ T : (Fin (endCount k) → ℝ) → (Fin k → ℝ) × Perfect (Fin (endCount k)),
      MeasurePreserving T (clockProduct (endCount k)) ((clockProduct k).prod (PMF.uniformOfFintype (Perfect (Fin (endCount k)))).toMeasure) ∧
      ∀ᵐ w ∂clockProduct (endCount k),
        let p := allPairs owner R s k w
        (T w).2.val=pairMate p ∧ ∀ h : ℝ,
        ((reveal (physicalRule owner R s) (T w).2 k [] univ).reverse.take (served (innovationGap (T w).1) k 0 h))=
          p.takeWhile (fun e => decide (w e.2≤h)) := by
  obtain ⟨J,law,records⟩ := raw_innovations owner R s
  refine ⟨Prod.swap ∘ J,Measure.measurePreserving_swap.comp law,?_⟩
  filter_upwards [records] with w rec
  obtain ⟨mate,eq,gaps⟩ := rec
  refine ⟨mate,?_⟩
  intro h
  change (reveal _ (J w).1 k [] univ).reverse.take (served (innovationGap (J w).2) k 0 h)=_
  rw [eq]
  let p := allPairs owner R s k w
  have len : p.length=k := by
    unfold p; rw [←eq,List.length_reverse,reveal_length]; simp
  have waits (i : Fin p.length) : ((withGaps w 0 p).map Prod.snd)[i.val]?=some (innovationGap (J w).2 (0+i.val)) := by
    have hi : i.val<k := lt_of_lt_of_eq i.isLt len
    simpa [innovationGap,hi,p] using gaps ⟨i.val,hi⟩
  simpa only [len,sub_zero] using serviced_pairs w p (innovationGap (J w).2) 0 0 h waits
end GTAll.Enumeration
