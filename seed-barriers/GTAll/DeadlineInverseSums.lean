import GTAll.DeadlineScalePayment

namespace GTAll.Quenched
open Real Finset

private theorem inverse_distance_step {x : ℝ} (xp : 0<x) :
    1/(x+1)^2≤1/x-1/(x+1) ∧
    1/(x+1)^4≤(1/x^3-1/(x+1)^3)/3 := by
  have x1 : 0<x+1 := by linarith
  constructor
  · rw [show 1/x-1/(x+1)=1/(x*(x+1)) by field_simp]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [xp]
  · rw [show (1/x^3-1/(x+1)^3)/3=((x+1)^3-x^3)/(x^3*(x+1)^3*3) by field_simp]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [xp, sq_nonneg x, pow_nonneg xp.le 3, pow_nonneg xp.le 4, pow_nonneg xp.le 5]

/-- Explicit discrete sums for the distance to a real stationary
point, with the endpoint kept outside the sum. No integral
approximation or assumption that the stationary point is integral. -/
theorem deadline_inverse_distance {h : ℝ} (u : ℕ) (space : (u:ℝ)<h) :
    (∑ i∈range u,1/(h-(i:ℝ))^2)≤1/(h-u)-1/h ∧
    (∑ i∈range u,1/(h-(i:ℝ))^4)≤(1/(h-u)^3-1/h^3)/3 := by
  induction u with
  | zero => simp
  | succ u ih =>
    have old : (u:ℝ)<h := by push_cast at space; linarith
    obtain ⟨two,four⟩ := ih old
    let x := h-((u+1:ℕ):ℝ)
    have xp : 0<x := sub_pos.mpr space
    have eq : x+1=h-u := by dsimp [x]; push_cast; ring
    have step := inverse_distance_step xp
    rw [eq] at step
    rw [sum_range_succ,sum_range_succ]
    constructor
    · linarith only [two,step.1]
    · linarith only [four,step.2]

/-- From the lower quadratic envelope of the nominal queue derive
simultaneously the uniform minimum, the inverse-time sum and the
inverse-square variance budget at all earlier service ranks. -/
theorem deadline_nominal_budgets (ψ : ℕ → ℝ) {h H c : ℝ} (u : ℕ) (space : (u:ℝ)<h)
    (Hp : 0<H) (cp : 0<c) (lower : ∀ i≤u,c*(h-(i:ℝ))^2/H≤ψ i) :
    (∀ i≤u,c*(h-(u:ℝ))^2/H≤ψ i) ∧
    (∑ i∈range u,(ψ i)⁻¹)≤(H/c)/(h-u) ∧
    (∑ i∈range u,((ψ i)⁻¹)^2)≤(H/c)^2/(3*(h-u)^3) := by
  have Hp' : 0<h := (Nat.cast_nonneg u).trans_lt space
  have minq (i) (iu : i≤u) : c*(h-(u:ℝ))^2/H≤ψ i := by
    apply le_trans _ (lower i iu)
    have hi : h-(u:ℝ)≤h-(i:ℝ) := sub_le_sub_left (by exact_mod_cast iu) h
    gcongr
    exact sub_nonneg.mpr space.le
  have weight (i) (iu : i≤u) : (ψ i)⁻¹≤(H/c)*(1/(h-i)^2) := by
    have hi : (i:ℝ)<h := (show (i:ℝ)≤u by exact_mod_cast iu).trans_lt space
    have qpos : 0<c*(h-i)^2/H := by have := sub_pos.mpr hi; positivity
    calc
      _ ≤ (c*(h-i)^2/H)⁻¹ := inv_anti₀ qpos (lower i iu)
      _ = _ := by field_simp [sub_ne_zero.mpr hi.ne']
  obtain ⟨two,four⟩ := deadline_inverse_distance u space
  have sc : 0≤H/c := by positivity
  refine ⟨minq,?_,?_⟩
  · apply (sum_le_sum (fun i hi => weight i (mem_range.mp hi).le)).trans
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left (two.trans (sub_le_self _ (by positivity))) sc).trans_eq
    ring
  · have each (i) (hi : i∈range u) : ((ψ i)⁻¹)^2≤(H/c)^2*(1/(h-i)^4) := by
      have pos : 0≤ψ i := (by positivity : 0≤c*(h-(i:ℝ))^2/H).trans (lower i (mem_range.mp hi).le)
      have nz : h-(i:ℝ)≠0 := sub_ne_zero.mpr (ne_of_gt ((show (i:ℝ)≤u by exact_mod_cast (mem_range.mp hi).le).trans_lt space))
      exact (pow_le_pow_left₀ (inv_nonneg.mpr pos) (weight i (mem_range.mp hi).le) 2).trans_eq (by field_simp [nz]; ring)
    apply (sum_le_sum each).trans
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left (four.trans (div_le_div_of_nonneg_right
      (sub_le_self _ (by positivity)) (by norm_num))) (sq_nonneg _)).trans_eq
    field_simp [sub_ne_zero.mpr space.ne']; ring

/-- A block of ranks of known length yields an explicit lower margin
in nominal time under the matching upper quadratic queue envelope. -/
theorem deadline_nominal_margin (ψ : ℕ → ℝ) {h H C : ℝ} (l u : ℕ)
    (space : (u:ℝ)<h) (Hp : 0<H) (Cp : 0<C)
    (positive : ∀ i∈Ico l u,0<ψ i) (upper : ∀ i∈Ico l u,ψ i≤C*(h-(i:ℝ))^2/H) :
    ((u-l:ℕ):ℝ)*H/(C*(h-l)^2)≤∑ i∈Ico l u,(ψ i)⁻¹ := by
  have f (i) (hi : i∈Ico l u) : H/(C*(h-l)^2)≤(ψ i)⁻¹ := by
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have di : 0≤h-(i:ℝ) := sub_nonneg.mpr ((show (i:ℝ)≤u by exact_mod_cast up.le).trans space.le)
    have dl : h-(i:ℝ)≤h-(l:ℝ) := sub_le_sub_left (by exact_mod_cast lo) h
    have maxq : ψ i≤C*(h-l)^2/H := (upper i hi).trans (by gcongr)
    calc
      _ = (C*(h-l)^2/H)⁻¹ := by rw [inv_div]
      _ ≤ _ := inv_anti₀ (positive i hi) maxq
  have result := sum_le_sum f
  simpa [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_div_assoc] using result

end GTAll.Quenched
