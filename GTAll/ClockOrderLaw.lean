import GTAll.ClockDistinct
import GTAll.PairingLaw

namespace GTAll.Clocks

open MeasureTheory Set Finset

noncomputable def rankCell {n : ℕ} (p : Equiv.Perm (Fin n)) := {w : Fin n → ℝ | Tuple.sort w=p}

theorem rank_cell_measurable {n : ℕ} (p : Equiv.Perm (Fin n)) : MeasurableSet (rankCell p) := by
  have e : rankCell p=⋂ i : Fin n,⋂ j : Fin n,⋂ (_ : i<j),
      {w : Fin n → ℝ | w (p i)<w (p j) ∨ (w (p i)=w (p j) ∧ p i<p j)} := by
    ext w
    simp only [rankCell,mem_setOf_eq,mem_iInter]
    rw [eq_comm,Tuple.eq_sort_iff]
    constructor
    · rintro ⟨mono,tie⟩ i j ij
      rcases (mono ij.le).lt_or_eq with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h,tie _ _ ij h⟩
    · intro h
      refine ⟨monotone_iff_forall_lt.mpr (fun i j ij => (h i j ij).elim le_of_lt (fun z => z.1.le)),?_⟩
      intro i j ij eq
      exact ((h i j ij).resolve_left (not_lt_of_ge eq.ge)).2
  rw [e]
  apply MeasurableSet.iInter; intro i
  apply MeasurableSet.iInter; intro j
  apply MeasurableSet.iInter; intro _
  have mi : Measurable (fun w : Fin n → ℝ => w (p i)) := measurable_pi_apply _
  have mj : Measurable (fun w : Fin n → ℝ => w (p j)) := measurable_pi_apply _
  by_cases h : p i<p j
  · simp only [h,and_true]
    exact (measurableSet_lt mi mj).union
      (measurableSet_eq_fun mi mj)
  · simpa [h] using (measurableSet_lt mi mj)

theorem rank_probability {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Measure.pi (fun _ : Fin n => lifetime)).real (rankCell p)=1/(n.factorial:ℝ) := by
  let P := Measure.pi (fun _ : Fin n => lifetime)
  let identity := Equiv.refl (Fin n)
  have equal (q : Equiv.Perm (Fin n)) : P.real (rankCell q)=P.real (rankCell identity) := by
    have same : rankCell q =ᵐ[P] (fun w : Fin n → ℝ => w ∘ q) ⁻¹' rankCell identity := by
      filter_upwards [clocks_injective n] with w hw
      change (Tuple.sort w=q)=(Tuple.sort (w ∘ q)=Equiv.refl _)
      apply propext
      rw [Tuple.sort_eq_refl_iff_monotone,eq_comm,Tuple.eq_sort_iff]
      exact and_iff_left (fun i j hij h => (hij.ne (q.injective (hw h))).elim)
    rw [measureReal_congr same,measureReal_def,← Measure.map_apply (clock_exchangeable n q).measurable
      (rank_cell_measurable identity),(clock_exchangeable n q).map_eq]
    rfl
  have total := sum_measureReal_preimage_singleton (μ:=P) (f:=Tuple.sort) (univ : Finset (Equiv.Perm (Fin n)))
    (fun q _ => rank_cell_measurable q)
  change (∑ q, P.real (rankCell q))=_ at total
  simp_rw [equal] at total
  simp [Fintype.card_perm] at total
  rw [equal]
  apply (eq_div_iff (by positivity)).mpr
  simpa [mul_comm] using total

end GTAll.Clocks
