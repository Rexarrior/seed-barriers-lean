import GTAll.DeadlineColumnBound
import GTAll.HigherBirthCounts
import GTAll.HybridRanks

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Revealment GTAll.Path
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def deadlineRow {n : ℕ} (T : Finset V) (q : V → ℕ) (r : ℕ) (v : V) (x : Bits (Fin n)) : ℝ :=
  if v∈T ∧ q v≤(univ.filter (fun i : Fin n => i.val<r ∧ x i=true)).card then 1 else 0

omit [Fintype V] in
private theorem row_mean_bound {n : ℕ} (T : Finset V) (q : V → ℕ) {k r R : ℕ}
    (floor : ∀ v∈T,k≤q v) (early : r≤R) (room : R≤n) (v : V) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    (∫ x,deadlineRow T q r v x ∂cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)) ≤
      if v∈T then (R.choose k:ℝ)*p^k else 0 := by
  by_cases member : v∈T
  · rw [if_pos member,cube_integral]
    let emb : Fin R ↪ Fin n := ⟨Fin.castLE room,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
    let I := univ.map emb
    apply (expect_mono (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩) (g:=fun x =>
      if k≤(I.filter (fun i => x i=true)).card then (1:ℝ) else 0) ?_).trans
    · simpa [I] using mark_subset_tail I k hp h1
    · intro x
      dsimp only
      unfold deadlineRow
      split
      · rename_i hit
        have sub : univ.filter (fun i : Fin n => i.val<r ∧ x i=true)⊆I.filter (fun i => x i=true) := by
          intro i hi
          obtain ⟨lt,bit⟩ := (mem_filter.mp hi).2
          exact mem_filter.mpr ⟨mem_map.mpr ⟨⟨i.val,lt.trans_le early⟩,mem_univ _,Fin.ext rfl⟩,bit⟩
        rw [if_pos ((floor v member).trans (hit.2.trans (card_le_card sub)))]
      · split <;> norm_num
  · simp [deadlineRow,member]

omit [Fintype V] in
private theorem row_variance_le_mean {n : ℕ} (T : Finset V) (q : V → ℕ) (r : ℕ) (v : V)
    (ν : Measure (Bits (Fin n))) [IsProbabilityMeasure ν] :
    variance (deadlineRow T q r v) ν≤∫ x,deadlineRow T q r v x ∂ν := by
  let Y := deadlineRow (n:=n) T q r v
  have lp : MemLp Y 2 ν := (memLp_two_iff_integrable_sq
    (measurable_of_countable _).aestronglyMeasurable).mpr Integrable.of_finite
  rw [variance_def' lp]
  apply (sub_le_self _ (sq_nonneg _)).trans_eq
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by dsimp [Y,deadlineRow]; split <;> norm_num)

/-- Bernstein on every deterministic rank for the row count occurring in
the hybrid queue, conditional on any fixed seed set and threshold vector.
The variance budget uses only the number of eligible nonseed rows and
the witness probability at the deterministic upper endpoint. -/
theorem deadline_mark_rows {n : ℕ} (L seed : Finset V) (q : V → ℕ) (k R : ℕ)
    (floor : ∀ v∈L \ seed,k≤q v) (room : R≤n) {p e : ℝ} (hp : 0<p) (h1 : p<1) (ep : 0<e) :
    let ν := cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)
    let P := Measure.pi (fun _ : V => ν)
    let count (x : V → Bits (Fin n)) (r : ℕ) := ((bornOutside L seed q n x r).card:ℝ)
    let V₀ := ((L \ seed).card:ℝ)*(R.choose k:ℝ)*p^k
    (∀ r≤R,(∫ x,count x r ∂P)≤V₀ ∧
      P.real {x | e≤|count x r-∫ y,count y r ∂P|}≤2*Real.exp (-(e^2)/(2*(V₀+e/3)))) ∧
    P.real {x | e≤running (fun r => count x r-∫ y,count y r ∂P) R}≤
      2*((R:ℝ)+1)*Real.exp (-(e^2)/(2*(V₀+e/3))) := by
  let T := L \ seed
  let ν := cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩)
  let P := Measure.pi (fun _ : V => ν)
  let V₀ := (T.card:ℝ)*(R.choose k:ℝ)*p^k
  let F (x : V → Bits (Fin n)) (r : ℕ) := ((bornOutside L seed q n x r).card:ℝ)
  have total (x : V → Bits (Fin n)) (r : ℕ) : F x r=∑ v,deadlineRow T q r v (x v) := by
    dsimp [F,bornOutside,deadlineRow,T]
    rw [sum_boole]
    apply congrArg (fun t : Finset V => (t.card:ℝ))
    ext v; simp
  have coord (r : ℕ) (v : V) : (∫ x,deadlineRow T q r v (x v) ∂P)=∫ y,deadlineRow T q r v y ∂ν := by
    have m := GTAll.Clocks.coordinate_law (fun _ : V => ν) v
    have eq : P.map (Function.eval v)=ν := m.map_eq
    rw [←eq,integral_map m.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have mean (r : ℕ) : (∫ x,F x r ∂P)=∑ v,∫ b,deadlineRow T q r v b ∂ν := by
    simp only [total,integral_finset_sum _ (fun _ _ => Integrable.of_finite),coord]
  have each (r : ℕ) (hr : r≤R) :
      (∫ x,F x r ∂P)≤V₀ ∧ P.real {x | e≤|F x r-∫ y,F y r ∂P|}≤2*Real.exp (-(e^2)/(2*(V₀+e/3))) := by
    have upper := sum_le_sum (s:=(univ : Finset V)) (fun v _ => row_mean_bound T q floor hr room v hp h1)
    have ub : (∑ v : V,∫ b,deadlineRow T q r v b ∂ν)≤V₀ :=
      upper.trans_eq (by simp [V₀,←sum_filter,nsmul_eq_mul,mul_assoc])
    refine ⟨(mean r).trans_le ub,?_⟩
    have bound := GTAll.Concentration.centered_product_bernstein (fun _ : V => ν) (deadlineRow T q r)
      (fun _ => measurable_of_countable _) (B:=1) (V:=V₀) one_pos (by dsimp [V₀]; positivity) ep
      (fun v x => by dsimp [deadlineRow]; split <;> norm_num) ((sum_le_sum
        (fun v _ => row_variance_le_mean T q r v ν)).trans ub)
    rw [mean r]
    simpa only [total,one_mul] using bound
  refine ⟨each,?_⟩
  let E (r : Fin (R+1)) := {x | e≤|F x r.val-∫ y,F y r.val ∂P|}
  have sub : {x | e≤running (fun r => F x r-∫ y,F y r ∂P) R}⊆⋃ r,E r := by
    intro x hx
    obtain ⟨r,hr,eq⟩ := running_attained (fun r => F x r-∫ y,F y r ∂P) R
    exact Set.mem_iUnion.mpr ⟨⟨r,by omega⟩,by simpa only [E,Set.mem_setOf_eq,←eq] using hx⟩
  exact (measureReal_mono (μ:=P) sub).trans ((measureReal_iUnion_fintype_le E).trans
    ((sum_le_sum (fun r _ => (each r.val (by omega)).2)).trans_eq (by simp [nsmul_eq_mul]; ring)))

end GTAll.Quenched
