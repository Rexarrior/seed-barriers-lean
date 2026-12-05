import GTAll.FixedOrderTaylor
import GTAll.Cubic

namespace GTAll.CubicFold
open Set

noncomputable def I (T d : ℝ) := Icc (0:ℝ) (T/d^2)
noncomputable def der (n : ℕ) (T d : ℝ) (F : ℝ → ℝ) := iteratedDerivWithin n F (I T d)
noncomputable def P (B K L x : ℝ) := B*x-K*x^2/2-L*x^3/6
noncomputable def Q (B K L x : ℝ) := B-K*x-L*x^2/2

structure Data (T d B K L C : ℝ) (F : ℝ → ℝ) : Prop where
  Tpos : 0 < T
  dpos : 0 < d
  smooth : ContDiffOn ℝ 4 F (I T d)
  monotone : MonotoneOn F (I T d)
  zero : F 0 = 0
  first : d*(1-der 1 T d F 0) = B
  second : der 2 T d F 0/d = K
  third : der 3 T d F 0/d^3 = L
  fourth : ∀ z ∈ I T d, |der 4 T d F z| ≤ C*d^4

variable {T d B K L C z : ℝ} {F : ℝ → ℝ}

private theorem shift (j n : ℕ) (u : ℝ) :
    iteratedDerivWithin n (der j T d F) (I T d) u = der (n+j) T d F u := by
  unfold der
  rw [iteratedDerivWithin_eq_iterate, iteratedDerivWithin_eq_iterate, Function.iterate_add_apply]
  exact congrArg (fun g => (fun a : ℝ → ℝ => derivWithin a (I T d))^[n] g u)
    (funext (fun _ => iteratedDerivWithin_eq_iterate))

private theorem remainder (h : Data T d B K L C F) (j n : ℕ) (hj : n+j = 3) (hz : z ∈ I T d) :
    |der j T d F z -
      ∑ i ∈ Finset.range (n+1), ((i.factorial : ℝ)⁻¹*z^i)*der (i+j) T d F 0| ≤
      C*d^4*z^(n+1)/n.factorial := by
  have hlen := div_pos h.Tpos (sq_pos_of_pos h.dpos)
  have hu := uniqueDiffOn_Icc hlen
  have hd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 4) hu).mp h.smooth
  have hs : ContDiffOn ℝ ((n+1 : ℕ) : WithTop ℕ∞) (der j T d F) (I T d) := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu).mpr
    constructor
    · intro i hi
      change ContinuousOn (iteratedDerivWithin i (der j T d F) (I T d)) (I T d)
      rw [funext (shift (F := F) (T := T) (d := d) j i)]
      exact hd.1 (i+j) (by omega)
    · intro i hi
      change DifferentiableOn ℝ (iteratedDerivWithin i (der j T d F) (I T d)) (I T d)
      rw [funext (shift (F := F) (T := T) (d := d) j i)]
      exact hd.2 (i+j) (by omega)
  have rem := taylor_mean_remainder_bound (n := n) hlen.le hs hz (C := C*d^4) (by
    intro y hy
    change |iteratedDerivWithin (n+1) (der j T d F) (I T d) y| ≤ _
    rw [shift, show n+1+j = 4 by omega]
    exact h.fourth y hy)
  change ‖der j T d F z - taylorWithinEval (der j T d F) n (I T d) 0 z‖ ≤ _ at rem
  simpa only [Real.norm_eq_abs, taylor_within_apply, sub_zero, smul_eq_mul, shift] using rem

/-- Taylor estimates simultaneously for every signed quadratic coefficient. -/
theorem cubic_taylor (h : Data T d B K L C F) (hz : z ∈ I T d) :
    |F z-((1-B/d)*z+K*d*z^2/2+L*d^3*z^3/6)| ≤ C*d^4*z^4/6 ∧
    |der 1 T d F z-(1-B/d+K*d*z+L*d^3*z^2/2)| ≤ C*d^4*z^3/2 ∧
    |der 2 T d F z-(K*d+L*d^3*z)| ≤ C*d^4*z^2 ∧
    |der 3 T d F z-L*d^3| ≤ C*d^4*z := by
  have f0 (y : ℝ) : der 0 T d F y = F y := by simp [der]
  have f1 : der 1 T d F 0 = 1-B/d := by
    have s := h.first; field_simp [h.dpos.ne']; linarith only [s]
  have f2 := (div_eq_iff h.dpos.ne').mp h.second
  have f3 := (div_eq_iff (pow_ne_zero 3 h.dpos.ne')).mp h.third
  have a := remainder h 0 3 rfl hz
  have b := remainder h 1 2 rfl hz
  have c := remainder h 2 1 rfl hz
  have e := remainder h 3 0 rfl hz
  norm_num [Finset.sum_range_succ,Nat.factorial,f0,h.zero,f1,f2,f3] at a b c e
  refine ⟨?_,?_,?_,?_⟩
  · convert a using 3; ring
  · convert b using 3; ring
  · convert c using 3; ring
  · exact e

theorem scaled_taylor (h : Data T d B K L C F) {x : ℝ} (hx : x ∈ Icc 0 T) :
    let z := x/d^2
    |d^3*(z-F z)-P B K L x| ≤ C*T^4/(6*d) ∧
    |d*(1-der 1 T d F z)-Q B K L x| ≤ C*T^3/(2*d) ∧
    |der 2 T d F z/d-(K+L*x)| ≤ C*T^2/d ∧
    |der 3 T d F z/d^3-L| ≤ C*T/d := by
  dsimp only
  have hd := h.dpos
  have h0 : (0:ℝ) ∈ I T d := ⟨le_rfl,by exact div_nonneg h.Tpos.le (sq_nonneg _)⟩
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.fourth 0 h0)) (pow_pos hd 4)
  have hz : x/d^2 ∈ I T d := ⟨div_nonneg hx.1 (sq_nonneg _),div_le_div_of_nonneg_right hx.2 (sq_nonneg _)⟩
  obtain ⟨a,b,c,e⟩ := cubic_taylor h hz
  have bound (n : ℕ) : C*x^n ≤ C*T^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) hC
  refine ⟨?_,?_,?_,?_⟩
  · have iden : d^3*(x/d^2-F (x/d^2))-P B K L x =
        -(d^3)*(F (x/d^2)-((1-B/d)*(x/d^2)+K*d*(x/d^2)^2/2+L*d^3*(x/d^2)^3/6)) := by
      unfold P; field_simp; ring
    rw [iden,abs_mul,abs_neg,abs_of_pos (pow_pos hd 3)]
    apply (mul_le_mul_of_nonneg_left a (pow_nonneg hd.le 3)).trans
    convert div_le_div_of_nonneg_right (bound 4) (by positivity : 0 ≤ 6*d) using 1
    field_simp; ring
  · have iden : d*(1-der 1 T d F (x/d^2))-Q B K L x =
        -d*(der 1 T d F (x/d^2)-(1-B/d+K*d*(x/d^2)+L*d^3*(x/d^2)^2/2)) := by
      unfold Q; field_simp; ring
    rw [iden,abs_mul,abs_neg,abs_of_pos hd]
    apply (mul_le_mul_of_nonneg_left b hd.le).trans
    convert div_le_div_of_nonneg_right (bound 3) (by positivity : 0 ≤ 2*d) using 1
    field_simp; ring
  · have iden : der 2 T d F (x/d^2)/d-(K+L*x) =
        (der 2 T d F (x/d^2)-(K*d+L*d^3*(x/d^2)))/d := by field_simp; ring
    rw [iden,abs_div,abs_of_pos hd]
    apply (div_le_div_of_nonneg_right c hd.le).trans
    convert div_le_div_of_nonneg_right (bound 2) hd.le using 1
    field_simp; ring
  · have iden : der 3 T d F (x/d^2)/d^3-L =
        (der 3 T d F (x/d^2)-L*d^3)/d^3 := by field_simp; ring
    rw [iden,abs_div,abs_of_pos (pow_pos hd 3)]
    apply (div_le_div_of_nonneg_right e (pow_nonneg hd.le _)).trans
    convert div_le_div_of_nonneg_right (by simpa using bound 1) hd.le using 1
    field_simp; ring

end GTAll.CubicFold
