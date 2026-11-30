import GTAll.GraphDeadlineCoefficients
import GTAll.QueueOrdinaryLabels

namespace GTAll.Quenched
open Finset
open Classical

/-- On every positive threshold assignment the complement of the outside
population is exactly the original threshold-one set. Its upper size bound
follows from the printed slack band without any threshold-tail assumption. -/
theorem outside_complement_from_slack {n : ℕ} (r : Fin n → ℕ) (pos : ∀ v,0<r v)
    {c d : ℝ} (cp : 0<c) (dp : 0<d) (np : 0<(n:ℝ))
    (band : |d*(1-(Fintype.card (Ordinary r):ℝ)*(d/n))-c|≤c/8) :
    let L := univ.filter (fun v => 2≤r v)
    (Lᶜ.card:ℝ)=(Fintype.card (Ordinary r):ℝ) ∧ (Lᶜ.card:ℝ)≤n/d := by
  let L := univ.filter (fun v => 2≤r v)
  let O := univ.filter (fun v => r v=1)
  have e : Lᶜ=O := by
    ext v
    have := pos v
    simp only [L,O,mem_compl,mem_filter,mem_univ,true_and]
    omega
  have size : O.card=Fintype.card (Ordinary r) := by simp [O,Ordinary,Fintype.card_subtype]
  have cpos : 0<d*(1-(Fintype.card (Ordinary r):ℝ)*(d/n)) := by
    linarith only [(abs_le.mp band).1,cp]
  have gain := pos_of_mul_pos_right cpos dp.le
  have price : (Fintype.card (Ordinary r):ℝ)*(d/n)≤1 := by linarith only [gain]
  dsimp only
  change (Lᶜ.card:ℝ)=_ ∧ (Lᶜ.card:ℝ)≤_
  rw [e,size]
  refine ⟨rfl,(le_div_iff₀ dp).mpr ?_⟩
  have h := mul_le_mul_of_nonneg_right price np.le
  calc (Fintype.card (Ordinary r):ℝ)*d = (Fintype.card (Ordinary r):ℝ)*(d/n)*n := by field_simp
       _ ≤ 1*(n:ℝ) := h
       _ = _ := one_mul _

end GTAll.Quenched
