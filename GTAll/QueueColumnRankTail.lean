import GTAll.QueueSeedRankTail
import GTAll.DeadlineColumnBound

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks GTAll.Path GTAll.Revealment
open Classical
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Endpoint fluctuation tail against the exact conditional column mean. The
column modulus starts with zero centered mass even with already seeded components. -/
theorem column_mass_overflow (H : ℕ) (z : C → ℕ) (seeded : Finset C) {p t : ℝ}
    (hp : 0<p) (h1 : p<1) (tp : 0<t) :
    let P := Measure.pi (fun c => cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
    let F (x : ∀ c,Bits (Fin H × Fin (z c))) (h : ℕ) :=
      ∑ c,if c∈seeded ∨ columnTime H (z c) (x c)≤h then (z c:ℝ) else 0
    P.real {x | t≤F x H-∫ y,F y H ∂P}≤16*p*H*(∑ c,(z c:ℝ)^3)/t^2 := by
  let P := Measure.pi (fun c => cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
  let F (x : ∀ c,Bits (Fin H × Fin (z c))) (h : ℕ) := ∑ c,if c∈seeded ∨ columnTime H (z c) (x c)≤h then (z c:ℝ) else 0
  let Z x h := F x h-∫ y,F y h ∂P
  let A x := running (fun j => Z x (0+j)-Z x 0) H
  have bound := column_modulus H z seeded 0 H (by omega) hp h1
  change (∫ x,(A x)^2 ∂P)≤_ at bound
  have start (x : ∀ c,Bits (Fin H × Fin (z c))) : F x 0=∑ c,if c∈seeded then (z c:ℝ) else 0 := by
    apply sum_congr rfl
    intro c _
    have positive : ¬columnTime H (z c) (x c)≤0 := by
      intro zero
      obtain ⟨i,_,_,hi⟩ := time_has_cell H (z c) (x c) (zero.trans (Nat.zero_le _))
      omega
    simp [positive]
  have zero (x) : Z x 0=0 := by simp only [Z,start,integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have sub : {x | t≤Z x H}⊆{x | t^2≤(A x)^2} := by
    intro x hx
    have upper : |Z x H|≤A x := calc
      |Z x H| = |Z x (0+H)-Z x 0| := by rw [zero_add,zero,sub_zero]
      _ ≤ A x := le_running (fun j => Z x (0+j)-Z x 0) (le_refl H)
    exact pow_le_pow_left₀ tp.le ((show t≤Z x H from hx).trans ((le_abs_self _).trans upper)) 2
  have tail := (mul_meas_ge_le_integral_of_nonneg (μ:=P) (.of_forall (fun x => sq_nonneg (A x))) Integrable.of_finite (t^2)).trans bound
  apply (measureReal_mono (μ:=P) sub).trans
  rw [le_div_iff₀ (sq_pos_of_pos tp)]
  linarith only [tail]

end GTAll.Quenched
