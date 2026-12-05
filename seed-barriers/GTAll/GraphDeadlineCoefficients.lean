import GTAll.DeadlineManuscriptMask
import GTAll.RetainedRectangleInputs

namespace GTAll.Service
open Finset GTAll.Quenched
open Classical
local instance (priority := 2000) graphCoeffFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The retained polynomial and rectangle bounds use the actual outside and
threshold-two population counts. In particular unseeded two rows are obtained
only after taking the full induced threshold-two count. -/
theorem graph_deadline_populations {n : ℕ} (r : Fin n → ℕ) (pos : ∀ v,0<r v)
    (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent]
    (S : Finset (Fin n)) (d : Fin n → ℝ) (scan : List (Fin n))
    (walk : H.ConnectedComponent → Fin n → List (Fin n)) (cap K : ℕ) (τ : Option ℝ) :
    let M := graphModel r H S d scan walk cap K τ
    let T := univ.filter (fun v => r v=2)
    (M.slow.card:ℝ)=(n:ℝ)-(univ.filter (fun v => r v=1)).card ∧
    M.slow.filter (fun v => r v=2)=T ∧ (T.card:ℝ)-((T \ S).card:ℝ)≤S.card := by
  have split := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (Fin n))) (fun v => r v=1)
  have slow : univ.filter (fun v => ¬r v=1)=univ.filter (fun v => 2≤r v) := by
    apply filter_congr
    intro v _
    have := pos v
    omega
  rw [slow,card_univ,Fintype.card_fin] at split
  dsimp only
  refine ⟨?_,?_,?_⟩
  · change ((univ.filter (fun v => 2≤r v)).card:ℝ)=_
    exact_mod_cast (show ((univ.filter (fun v => 2≤r v)).card:ℤ)=(n:ℤ)-(univ.filter (fun v => r v=1)).card by omega)
  · ext v
    change v∈((univ.filter (fun v => 2≤r v)).filter (fun v => r v=2)) ↔ v∈univ.filter (fun v => r v=2)
    simp only [mem_filter,mem_univ,true_and]
    omega
  · let T := univ.filter (fun v => r v=2)
    have z := card_sdiff_add_card_inter T S
    have le := card_le_card (inter_subset_right (s₁:=T) (s₂:=S))
    change (T.card:ℝ)-((T \ S).card:ℝ)≤S.card
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show T.card≤S.card+(T \ S).card by omega))

end GTAll.Service
