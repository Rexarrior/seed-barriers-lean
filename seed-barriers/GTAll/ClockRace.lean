import GTAll.ClockSurvival
import GTAll.ClockOrderLaw

namespace GTAll.Clocks

open MeasureTheory Set Finset

theorem shift_order {n : ℕ} (w : Fin n → ℝ) (u : ℝ) :
    Tuple.sort (fun i => w i-u)=Tuple.sort w := by
  let p := Tuple.sort w
  apply Eq.symm
  apply Tuple.eq_sort_iff.mpr
  obtain ⟨ord,tie⟩ := (Tuple.eq_sort_iff (f:=w) (σ:=p)).mp rfl
  constructor
  · intro i j h; exact sub_le_sub_right (ord h) _
  · intro i j h eq; exact tie i j h (sub_left_inj.mp eq)

/-- A full order cell is independent of the minimum surviving beyond u.
    The first partner under any nonempty end set is its earliest end. -/
theorem order_and_survival {n : ℕ} (p : Equiv.Perm (Fin n)) {u : ℝ} (hu : 0≤u) :
    (Measure.pi (fun _ : Fin n => lifetime)).real
      (rankCell p ∩ {w | ∀ i,u<w i})=Real.exp (-u)^n/n.factorial := by
  let P := Measure.pi (fun _ : Fin n => lifetime)
  let B := Set.univ.pi (fun _ : Fin n => Ioi u)
  have eq : B={w : Fin n → ℝ | ∀ i,u<w i} := by ext; simp [B,Set.mem_pi]
  let T := fun (w : Fin n → ℝ) i => w i-u
  have mt : Measurable T := measurable_pi_lambda _ (fun i => (measurable_pi_apply i).sub measurable_const)
  have pre : T ⁻¹' rankCell p=rankCell p := by ext w; simp [T,rankCell,shift_order]
  have mass := congrArg (fun m : Measure (Fin n → ℝ) => m (rankCell p)) (residual_array n hu)
  change (P.restrict B).map T (rankCell p)=(ENNReal.ofReal (Real.exp (-u))^n • P) (rankCell p) at mass
  rw [Measure.map_apply mt (rank_cell_measurable p),pre,Measure.restrict_apply (rank_cell_measurable p),
    Measure.smul_apply,smul_eq_mul] at mass
  rw [←eq]
  change (P (rankCell p ∩ B)).toReal=_
  rw [mass,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change Real.exp (-u)^n*(Measure.pi (fun _ : Fin n => lifetime)).real (rankCell p)=_
  rw [rank_probability]; ring

theorem all_survive (n : ℕ) {u : ℝ} (hu : 0≤u) :
    (Measure.pi (fun _ : Fin n => lifetime)).real {w | ∀ i,u<w i}=Real.exp (-n*u) := by
  rw [show {w : Fin n → ℝ | ∀ i,u<w i}=Set.univ.pi (fun _ => Ioi u) by ext; simp [Set.mem_pi],
    measureReal_def,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,clock_tail hu,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [←Real.exp_nat_mul]; congr 1; ring

end GTAll.Clocks
