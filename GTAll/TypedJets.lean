import GTAll.PrescribedCalculus
import GTAll.PrescribedDegree
import GTAll.ClockMixture

namespace GTAll.TypedMargin
open Finset Set GTAll.Rows GTAll.Prescribed GTAll.Clocks
set_option autoImplicit false
variable {ι : Type*} [Fintype ι]

noncomputable def typedResponse (degree : ι → ℕ) (d : ℝ) (g : ι → ℕ → ℝ) (z : ℝ) :=
  ∑ i,weight degree d i*bin z (degree i-1) (g i)

theorem typed_physical_response [Nonempty ι] (degree : ι → ℕ) {d : ℝ} 
    (avg : mean (fun i => (degree i:ℝ))=d) (g : ι → ℕ → ℝ) (z : ℝ) :
    typedResponse degree d g z=vertexResponse degree g z := by
  have pop : 0<(Fintype.card ι:ℝ) := by positivity
  have size : (∑ i,(degree i:ℝ))=Fintype.card ι*d := by
    unfold mean at avg; field_simp at avg; linarith only [avg]
  unfold typedResponse vertexResponse
  rw [size,Finset.sum_div]
  apply sum_congr rfl; intro i _
  dsimp [weight]; ring

theorem typed_smooth (degree : ι → ℕ) (d : ℝ) (g : ι → ℕ → ℝ) (j : WithTop ℕ∞) :
    ContDiff ℝ j (typedResponse degree d g) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (bin_smooth _ _ _)

theorem typed_derivative (degree : ι → ℕ) (d : ℝ) (g : ι → ℕ → ℝ) (j : ℕ) (z : ℝ) :
    iteratedDeriv j (typedResponse degree d g) z =
      ∑ i, weight degree d i*((degree i-1).descFactorial j : ℝ)*bin z (degree i-1-j) (delta^[j] (g i)) := by
  classical
  let row (i : ι) (z : ℝ) := weight degree d i*bin z (degree i-1) (g i)
  have sm (i : ι) := (contDiff_const.mul (bin_smooth (degree i-1) (g i) j) :
      ContDiff ℝ j (row i))
  have e (t : Finset ι) : iteratedDeriv j (fun z => ∑ i ∈ t,row i z) z =
      ∑ i ∈ t,iteratedDeriv j (row i) z := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
        induction n with
        | zero => simp
        | succ n ih => funext x; rw [iteratedDeriv_succ,ih,deriv_const]
      exact congrFun (hz j) z
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      change iteratedDeriv j (row i + fun z => ∑ a ∈ t,row a z) z = _
      have st : ContDiff ℝ j (fun z => ∑ a ∈ t,row a z) := ContDiff.sum (fun a _ => sm a)
      rw [iteratedDeriv_add (sm i).contDiffAt st.contDiffAt,ih]
  change iteratedDeriv j (fun z => ∑ i,row i z) z = _
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedDeriv j (fun z => weight degree d i*bin z (degree i-1) (g i)) z = _
  rw [iteratedDeriv_const_mul (bin_smooth (degree i-1) (g i) j).contDiffAt,iteratedDeriv_eq_iterate,bin_deriv_iter]
  ring


noncomputable def typedB (degree : ι → ℕ) (d : ℝ) (g : ι → ℕ → ℝ) :=
  1-∑ i,weight degree d i*((degree i-1).descFactorial 1:ℝ)*g i 1
noncomputable def typedK (degree : ι → ℕ) (d : ℝ) (g : ι → ℕ → ℝ) :=
  ∑ i,weight degree d i*((degree i-1).descFactorial 2:ℝ)*(g i 2-2*g i 1)

theorem typed_jets (degree : ι → ℕ) (d : ℝ) (g : ι → ℕ → ℝ) (zero : ∀ i,g i 0=0) :
    typedResponse degree d g 0=0 ∧ deriv (typedResponse degree d g) 0=1-typedB degree d g ∧
      iteratedDeriv 2 (typedResponse degree d g) 0=typedK degree d g := by
  refine ⟨by simp [typedResponse,at_zero,zero],?_,?_⟩
  · rw [← iteratedDeriv_one,typed_derivative]
    simp [at_zero,Function.iterate_succ_apply',delta,zero,typedB]
  · rw [typed_derivative]
    simp only [at_zero,Function.iterate_succ_apply',Function.iterate_zero,Function.id_def,typedK]
    apply sum_congr rfl; intro i _; dsimp [delta]; rw [zero]; ring

theorem uniform_third (degree : ι → ℕ) {d : ℝ} (dp : 0<d)
    (avg : mean (fun i => (degree i:ℝ))=d) (envelope : ∀ i,(degree i:ℝ)≤2*d)
    (g : ι → ℕ → ℝ) (bounded : ∀ i j,|g i j|≤1) {z : ℝ} (hz : z∈Set.Icc 0 1) :
    |iteratedDeriv 3 (typedResponse degree d g) z|≤64*d^3 := by
  rw [typed_derivative]
  have weights := weight_sum dp avg
  have term (i : ι) : |weight degree d i*((degree i-1).descFactorial 3:ℝ)*
      bin z (degree i-1-3) (delta^[3] (g i))|≤weight degree d i*(64*d^3) := by
    have wi : 0≤weight degree d i := by dsimp [weight]; positivity
    have row : |bin z (degree i-1-3) (delta^[3] (g i))|≤8 := by
      have hg (k : ℕ) : |(delta^[3] (g i)) k|≤8 := by convert abs_delta (bounded i) 3 k using 1; norm_num
      exact abs_le.mpr (bin_range hz.1 hz.2 _ (fun j => (abs_le.mp (hg j)).1) (fun j => (abs_le.mp (hg j)).2))
    have pow : ((degree i-1).descFactorial 3:ℝ)≤(2*d)^3 := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity : 0≤(degree i:ℝ)) (envelope i) 3)
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    rw [abs_mul,abs_mul,abs_of_nonneg wi,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ wi
    convert mul_le_mul pow row (abs_nonneg _) (pow_nonneg (by linarith) _) using 1; ring
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => term i)).trans_eq ?_)
  rw [←sum_mul,weights,one_mul]

end GTAll.TypedMargin
