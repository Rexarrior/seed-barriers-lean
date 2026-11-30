import GTAll.PrescribedMixture
import Mathlib.Data.Nat.Factorial.Cast

namespace GTAll.Prescribed
open Set GTAll.Rows

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def b (degree : ι → ℕ) (d : ℝ) (g : ℕ → ℝ) := 1-g 1*moment degree d 1
noncomputable def K (degree : ι → ℕ) (d : ℝ) (g : ℕ → ℝ) := (g 2-2*g 1)*moment degree d 2

structure ListData (c C q d : ℝ) (degree : ι → ℕ) (g : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < degree i
  exact_mean : mean (fun i => (degree i : ℝ))=d
  envelope : ∀ i, |(degree i : ℝ)-d| ≤ C*Real.sqrt d
  zero : g 0=0
  bounded : ∀ j, g j ∈ Icc 0 1
  monotone : Monotone g
  first_mass : g 1=(1-c/d)/d
  second_mass : q ≤ g 2-g 1

private theorem mean_const (a : ℝ) : mean (fun _ : ι => a)=a := by
  unfold mean; simp [nsmul_eq_mul, (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0)]

theorem variance_deficit {degree : ι → ℕ} {d c C q : ℝ} {g : ℕ → ℝ}
    (m : ListData c C q d degree g) (hd : 0 < d) :
    let v := mean (fun i => ((degree i : ℝ)-d)^2)/d
    0 ≤ v ∧ v ≤ C^2 ∧ b degree d g = (c+1-v)/d+c*(v-1)/d^2 := by
  let v := mean (fun i => ((degree i : ℝ)-d)^2)/d
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have mn := m.exact_mean
  have sumd : ∑ i,(degree i : ℝ) = n*d := by
    change n⁻¹ * ∑ i,(degree i : ℝ) = d at mn
    field_simp at mn; linarith only [mn]
  have hv0 : 0 ≤ v := by
    apply div_nonneg _ hd.le
    exact mul_nonneg (inv_nonneg.mpr hn.le) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hv1 : v ≤ C^2 := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ mean (fun _ : ι => C^2*d) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
        apply Finset.sum_le_sum
        intro i _
        have en := m.envelope i
        have hh := pow_le_pow_left₀ (abs_nonneg _) en 2
        simpa only [sq_abs,mul_pow,Real.sq_sqrt hd.le] using hh
      _ = _ := mean_const _
  have mom : moment degree d 1 = d+v-1 := by
    have eq (i : ι) : (degree i : ℝ)*((degree i-1).descFactorial 1 : ℝ) =
        ((degree i : ℝ)-d)^2 + (2*d-1)*(degree i : ℝ)-d^2 := by
      rw [Nat.descFactorial_one,Nat.cast_sub (m.positive i),Nat.cast_one]; ring
    have eqsum := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun i _ => eq i)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,sumd] at eqsum
    have fact : moment degree d 1 = n⁻¹/d*∑ i,(degree i : ℝ)*((degree i-1).descFactorial 1 : ℝ) := by
      rw [Finset.mul_sum]; unfold moment
      apply Finset.sum_congr rfl
      intro i _; unfold weight; dsimp [n]; ring
    rw [fact]
    change _ = d+n⁻¹*(∑ i,((degree i : ℝ)-d)^2)/d-1
    change _ = _ + _ - n*d^2 at eqsum
    rw [eqsum]; field_simp; ring
  refine ⟨hv0,hv1,?_⟩
  change b degree d g = (c+1-v)/d+c*(v-1)/d^2
  unfold b; rw [mom,m.first_mass]; field_simp; ring

omit [Nonempty ι] in
theorem response_jets {degree : ι → ℕ} {d c C q : ℝ} {g : ℕ → ℝ}
    (m : ListData c C q d degree g) :
    iteratedDeriv 1 (response degree d g) 0 = 1-b degree d g ∧
    iteratedDeriv 2 (response degree d g) 0 = K degree d g := by
  rw [response_at_zero,response_at_zero]
  constructor <;> simp [Function.iterate_succ_apply',delta,m.zero,b,K] <;> ring

/-- The degree envelope cancels to first order in the linear coefficient.
    For large d every excess binomial has enough trials for comparable curvature. -/
theorem coefficient_bounds {degree : ι → ℕ} {d c C q : ℝ} {g : ℕ → ℝ}
    (m : ListData c C q d degree g) (hq : 0 < q) (hd : 16 ≤ d)
    (reg : C*Real.sqrt d ≤ d/2) (mass : (1-c/d)/d ≤ q/2) :
    q*d^2/32 ≤ K degree d g ∧ K degree d g ≤ 4*d^2 ∧
    |b degree d g| ≤ ((|c|+1+C^2)+|c| *(C^2+1))/d ∧
    (∀ z ∈ Icc 0 1, |iteratedDeriv 3 (response degree d g) z| ≤ 64*d^3) := by
  have dp : 0 < d := by linarith
  have ws := weight_sum dp m.exact_mean
  have w0 (i : ι) : 0 ≤ weight degree d i := by unfold weight; positivity
  have db (i : ι) : d/2 ≤ (degree i : ℝ) ∧ (degree i : ℝ) ≤ 2*d :=
    ⟨by linarith [(abs_le.mp (m.envelope i)).1],by linarith [(abs_le.mp (m.envelope i)).2]⟩
  have mk : moment degree d 2 ∈ Icc (d^2/16) (4*d^2) := by
    apply mix_bound w0 ws
    intro i; rw [Nat.cast_descFactorial_two,Nat.cast_sub (m.positive i),Nat.cast_one]
    have dl : d/4 ≤ (degree i : ℝ)-1-1 := by linarith [(db i).1]
    have du : (degree i : ℝ)-1 ≤ 2*d := by linarith [(db i).2]
    constructor
    · nlinarith only [mul_le_mul (show d/4 ≤ (degree i : ℝ)-1 by linarith) dl (by positivity) (by linarith : 0 ≤ (degree i : ℝ)-1)]
    · nlinarith only [mul_le_mul du (show (degree i : ℝ)-1-1 ≤ 2*d by linarith) (by linarith : 0 ≤ (degree i : ℝ)-1-1) (by positivity : 0 ≤ 2*d)]
  have kq : q/2 ≤ g 2-2*g 1 := by linarith [m.second_mass,m.first_mass]
  have kq1 : g 2-2*g 1 ≤ 1 := by linarith [(m.bounded 2).2,(m.bounded 1).1]
  have v := variance_deficit m dp
  let v₀ := mean (fun i => ((degree i : ℝ)-d)^2)/d
  change 0 ≤ v₀ ∧ v₀ ≤ C^2 ∧ _ at v
  refine ⟨?_,?_,?_,?_⟩
  · unfold K
    nlinarith only [mul_le_mul kq mk.1 (by positivity) (by linarith : 0 ≤ g 2-2*g 1)]
  · unfold K
    simpa only [one_mul] using mul_le_mul kq1 mk.2 ((by positivity : 0 ≤ d^2/16).trans mk.1) zero_le_one
  · rw [v.2.2]; change |(c+1-v₀)/d+c*(v₀-1)/d^2| ≤ _
    have va : |v₀-1| ≤ C^2+1 := abs_le.mpr ⟨by linarith [v.1,sq_nonneg C],by linarith [v.2.1]⟩
    have vb : |c+1-v₀| ≤ |c|+1+C^2 := abs_le.mpr
      ⟨by linarith [neg_abs_le c,v.2.1],by linarith [le_abs_self c,v.1,sq_nonneg C]⟩
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_div,abs_mul,abs_of_pos dp,abs_of_pos (sq_pos_of_pos dp)]
    have aa := div_le_div_of_nonneg_right vb dp.le
    have ab := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left va (abs_nonneg c)) (sq_nonneg d)
    have ac := div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg c) (by positivity : 0 ≤ C^2+1))
      dp (show d ≤ d^2 by nlinarith [sq_nonneg (d-1)])
    rw [add_div]; exact add_le_add aa (ab.trans ac)
  · intro z hz
    rw [iterated_response]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i,weight degree d i*(64*d^3) := by
        apply Finset.sum_le_sum
        intro i _
        have bd := abs_delta (g := g) (c := 1) (fun j => by rw [abs_of_nonneg (m.bounded j).1]; exact (m.bounded j).2) 3
        have vb := bin_range hz.1 hz.2 (degree i-1-3)
          (fun j => (abs_le.mp (bd j)).1) (fun j => (abs_le.mp (bd j)).2)
        have hh : ((degree i-1).descFactorial 3 : ℝ) ≤ (2*d)^3 := by
          apply le_trans (by exact_mod_cast Nat.descFactorial_le_pow (degree i-1) 3 :
            ((degree i-1).descFactorial 3 : ℝ) ≤ ((degree i-1 : ℕ) : ℝ)^3)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((by exact_mod_cast Nat.sub_le (degree i) 1 :
            ((degree i-1 : ℕ) : ℝ) ≤ degree i).trans (db i).2) 3
        rw [abs_mul,abs_mul,abs_of_nonneg (w0 i),abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (w0 i)
        have hval := abs_le.mpr vb
        nlinarith only [mul_le_mul hh hval (abs_nonneg _) (by positivity : 0 ≤ (2*d)^3)]
      _ = _ := by rw [← Finset.sum_mul,ws,one_mul]

end GTAll.Prescribed
