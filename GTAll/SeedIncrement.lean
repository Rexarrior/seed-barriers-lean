import GTAll.SeedDraw

namespace GTAll.SeedDraw

open Finset
variable {I : Type*} [DecidableEq I]

/-- Conditional mean change after one draw from a remaining population of n labels,
    with k+1 draws remaining. Includes the final draw when n=1. -/
theorem draw_increment (S : Finset I) (g : I → ℝ) {k : ℕ} (hk : k+1≤S.card) {x : I} (hx : x∈S) :
    g x+k*avg (S.erase x) g-((k:ℝ)+1)*avg S g =
    ((S.card:ℝ)-(k+1))/((S.card:ℝ)-1)*(g x-avg S g) := by
  by_cases one : S.card=1
  · have ks : k=0 := by omega
    obtain ⟨y,rfl⟩ := card_eq_one.mp one
    simp at hx; subst x; simp [avg,ks]
  have pos : (0:ℝ)<S.card := by exact_mod_cast (show 0<S.card by omega)
  have gap : (1:ℝ)<S.card := by exact_mod_cast (show 1<S.card by omega)
  have diff : ∑ i∈S.erase x,g i=(∑ i∈S,g i)-g x := by
    have eq := sum_erase_add _ g hx
    linarith
  unfold avg; rw [diff,card_erase_of_mem hx,Nat.cast_sub (by omega : 1≤S.card)]
  push_cast
  field_simp [pos.ne',(sub_pos.mpr gap).ne']; ring

omit [DecidableEq I] in
theorem population_avg_bounds (S : Finset I) (g : I → ℝ) {D : ℝ} (hn : S.Nonempty)
    (hg : ∀ i∈S,g i∈Set.Icc 0 D) : avg S g∈Set.Icc 0 D := by
  have card : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hn
  refine ⟨div_nonneg (sum_nonneg (fun i hi => (hg i hi).1)) card.le,(div_le_iff₀ card).mpr ?_⟩
  exact (sum_le_sum (s:=S) (fun i hi => (hg i hi).2)).trans_eq (by simp [mul_comm])

theorem increment_properties (S : Finset I) (g : I → ℝ) {D : ℝ} {k : ℕ} (hk : k+1≤S.card)
    (hg : ∀ i∈S,g i∈Set.Icc 0 D) :
    let inc := fun x => g x+k*avg (S.erase x) g-((k:ℝ)+1)*avg S g
    (∑ x∈S,inc x)=0 ∧ (∀ x∈S,|inc x|≤D) := by
  let c := ((S.card:ℝ)-(k+1))/((S.card:ℝ)-1)
  have hn : 0<S.card := by omega
  have hp : (0:ℝ)<S.card := by exact_mod_cast hn
  have non : S.Nonempty := card_pos.mp hn
  have mc := population_avg_bounds S g non hg
  have c0 : 0≤c := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (sub_nonneg.mpr (by exact_mod_cast hn))
  have c1 : c≤1 := by
    by_cases one : S.card=1
    · simp [c,one]
    · have gap : (1:ℝ)<S.card := by exact_mod_cast (show 1<S.card by omega)
      apply (div_le_iff₀ (sub_pos.mpr gap)).mpr; linarith [Nat.cast_nonneg (α:=ℝ) k]
  dsimp only
  constructor
  · rw [sum_congr rfl (fun x hx => draw_increment S g hk hx),←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change c*((∑ x∈S,g x)-S.card*((∑ x∈S,g x)/S.card))=0
    field_simp [hp.ne']
  · intro x hx; rw [draw_increment S g hk hx,abs_mul,abs_of_nonneg c0]
    have b : |g x-avg S g|≤D := by rw [abs_le]; constructor <;> linarith [(hg x hx).1,(hg x hx).2,mc.1,mc.2]
    exact (mul_le_mul_of_nonneg_right c1 (abs_nonneg _)).trans (by simpa using b)

end GTAll.SeedDraw
