import GTAll.ClockDrift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace GTAll.SeedDraw

open Finset

variable {I : Type*} [DecidableEq I]

noncomputable def avg {E : Type*} (S : Finset E) (f : E → ℝ) := (∑ x∈S,f x)/S.card

/-- Weighted double counting of all k+1 element subsets by the identity of the
    first draw, followed by a uniform k-subset of the remaining population. -/
theorem subset_first (S : Finset I) {k : ℕ} (hk : k+1≤S.card) (f : Finset I → ℝ) :
    avg (S.powersetCard (k+1)) f =
    avg S (fun x => avg ((S.erase x).powersetCard k) (fun T => f (insert x T))) := by
  classical
  let A := S.powersetCard (k+1)
  have fibre (x : I) (hx : x∈S) :
      (∑ T∈(S.erase x).powersetCard k,f (insert x T))=∑ U∈A,if x∈U then f U else 0 := by
    rw [←sum_filter]
    refine sum_bij' (s:=(S.erase x).powersetCard k) (t:=A.filter (fun U => x∈U)) (fun T _ => insert x T) (fun U _ => U.erase x) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hT
      have no : x∉T := fun h => (not_mem_erase _ _) (sub h)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx (sub.trans (erase_subset _ _)),by simp [no,size]⟩,mem_insert_self _ _⟩
    · intro U hU
      obtain ⟨h,inU⟩ := mem_filter.mp hU
      obtain ⟨sub,size⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨erase_subset_erase x sub,by simp [card_erase_of_mem inU,size]⟩
    · intro T hT
      exact erase_insert (fun h => (not_mem_erase _ _) ((mem_powersetCard.mp hT).1 h))
    · intro U hU
      exact insert_erase (mem_filter.mp hU).2
    · intros; rfl
  have total : (∑ x∈S,∑ U∈A,if x∈U then f U else 0)=((k:ℝ)+1)*(∑ U∈A,f U) := by
    rw [sum_comm,mul_sum]; apply sum_congr rfl
    intro U hU
    obtain ⟨sub,size⟩ := mem_powersetCard.mp hU
    rw [sum_ite_mem,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,size]; push_cast; rfl
  let n := S.card
  have hn : 0<n := by dsimp [n]; omega
  have denom : (0:ℝ)<(n-1).choose k := by exact_mod_cast Nat.choose_pos (show k≤n-1 by dsimp [n]; omega)
  have large : (0:ℝ)<n.choose (k+1) := by exact_mod_cast Nat.choose_pos hk
  have ratio : ((k:ℝ)+1)*n.choose (k+1)=(n:ℝ)*(n-1).choose k := by
    exact_mod_cast (by simpa using GTAll.Energy.gain_coefficient n (k+1) (by omega) hn)
  have split (x : I) (hx : x∈S) : avg ((S.erase x).powersetCard k) (fun T => f (insert x T))=
      (∑ U∈A,if x∈U then f U else 0)/((n-1).choose k:ℕ) := by
    unfold avg; rw [fibre _ hx,card_powersetCard,card_erase_of_mem hx]
  change (∑ T∈S.powersetCard (k+1),f T)/((S.powersetCard (k+1)).card:ℝ)=(∑ x∈S,avg ((S.erase x).powersetCard k) (fun T => f (insert x T)))/(S.card:ℝ)
  rw [sum_congr rfl split,←sum_div,total,card_powersetCard]
  change (∑ U∈A,f U)/(n.choose (k+1):ℝ)=((k:ℝ)+1)*(∑ U∈A,f U)/((n-1).choose k:ℝ)/n
  have nz : (n:ℝ)≠0 := by positivity
  field_simp [large.ne',denom.ne',nz]
  linear_combination -(∑ U∈A,f U)*ratio

end GTAll.SeedDraw
