import GTAll.SeedMGF

namespace GTAll.SeedDraw

open Finset

private theorem avg_mono {I : Type*} (S : Finset I) {f g : I → ℝ} (h : ∀ i∈S,f i≤g i) :
    avg S f≤avg S g := div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private theorem avg_scale {I : Type*} (S : Finset I) (f : I → ℝ) (c : ℝ) :
    avg S (fun i => c*f i)=c*avg S f := by unfold avg; rw [←mul_sum]; ring

/-- Exponential moment of the actual uniform fixed-cardinality subset about the
    exact sample mean. The sign of t is arbitrary. -/
theorem subset_mgf {I : Type*} [DecidableEq I] (g : I → ℝ) {D : ℝ} (hD : 0<D) (t : ℝ) (k : ℕ)
    (S : Finset I) (hk : k≤S.card) (hg : ∀ i∈S,g i∈Set.Icc 0 D) :
    avg (S.powersetCard k) (fun T => Real.exp (t*((∑ i∈T,g i)-k*avg S g)))≤
      Real.exp (k*((t*D)^2/2)) := by
  induction k generalizing S with
  | zero => simp [avg]
  | succ k ih =>
    let inc := fun x => g x+k*avg (S.erase x) g-((k:ℝ)+1)*avg S g
    let C := Real.exp (k*((t*D)^2/2))
    have cond := increment_properties S g hk hg
    have hn : S.Nonempty := card_pos.mp (by omega)
    have base := draw_mgf S inc t hD hn cond.1 cond.2
    rw [subset_first S hk]
    have row (x : I) (hx : x∈S) :
        avg ((S.erase x).powersetCard k) (fun T => Real.exp (t*((∑ i∈insert x T,g i)-(k+1:ℕ)*avg S g)))≤
        C*Real.exp (t*inc x) := by
      let A := (S.erase x).powersetCard k
      let F := fun T : Finset I => Real.exp (t*((∑ i∈T,g i)-k*avg (S.erase x) g))
      have split (T : Finset I) (hT : T∈A) : Real.exp (t*((∑ i∈insert x T,g i)-(k+1:ℕ)*avg S g))=
          Real.exp (t*inc x)*F T := by
        have no : x∉T := fun h => not_mem_erase _ _ ((mem_powersetCard.mp hT).1 h)
        rw [sum_insert no]; dsimp [F,inc]; rw [←Real.exp_add]; congr 1; push_cast; ring
      have equality : avg A (fun T => Real.exp (t*((∑ i∈insert x T,g i)-(k+1:ℕ)*avg S g)))=
          avg A (fun T => Real.exp (t*inc x)*F T) := by exact congrArg (fun z : ℝ => z/(A.card:ℝ)) (sum_congr rfl split)
      have cap : k≤(S.erase x).card := by rw [card_erase_of_mem hx]; omega
      have inner := ih (S.erase x) cap (fun i hi => hg i (mem_of_mem_erase hi))
      rw [equality,avg_scale,mul_comm C]
      exact mul_le_mul_of_nonneg_left inner (Real.exp_pos _).le
    apply (avg_mono S row).trans
    rw [avg_scale]
    apply (mul_le_mul_of_nonneg_left base (Real.exp_pos _).le).trans_eq
    dsimp [C]; rw [←Real.exp_add]; congr 1; push_cast; ring

end GTAll.SeedDraw
