import GTAll.EnumerationRareDefects
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing GTAll.GraphPorts GTAll.Clocks Real
open scoped Classical

private theorem off_diagonal_mass {V : Type*} [Fintype V] [DecidableEq V] (A : V → ℝ) (positive : ∀ v,0≤A v) :
    (∑ z : OrderedDistinct V,A z.1*A z.2.val)≤(∑ v,A v)^2 := by
  classical
  rw [Fintype.sum_sigma,sq,sum_mul]
  apply sum_le_sum
  intro v _
  change (∑ j : {u : V // u ≠ v},A v*A j.val)≤A v*∑ j,A j
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (positive v)
  have split := Fintype.sum_subtype_add_sum_subtype (fun u : V => u≠v) A
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun u _ => positive u.val))).trans_eq split

/-- For bounded total second factorial moment the claimed logarithmic
accuracy follows directly from physical pairing witnesses. The
constant is explicit, and no asymptotic enumeration formula is an
input. The general growing-moment regime is a separate statement. -/
theorem bounded_factorial_mass_log_price {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) (C : ℝ) (Cn : 0≤C) (many : 6≤Fintype.card E) :
    let L : ℝ := Fintype.card E
    let A (v : V) : ℝ := (Fintype.card (Port owner v)).descFactorial 2
    let T := ∑ v,A v
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure.real {f : Perfect E | SimpleEnds owner f.val}
    T≤C → 2*(2*C+4*C^2)≤L →
      |log P+(T/L)/2+(T/L)^2/4|≤9*(C+C^2)/L := by
  classical
  intro L A T P size large
  have L6 : 6≤L := by dsimp only [L]; exact_mod_cast many
  have lp : 0<L := by linarith only [L6]
  have one : 1≤L := by linarith only [L6]
  have positive (v) : 0≤A v := Nat.cast_nonneg _
  have tn : 0≤T := sum_nonneg (fun v _ => positive v)
  have c2 := pow_le_pow_left₀ tn size 2
  let μ := (PMF.uniformOfFintype (Perfect E)).toMeasure
  let bad := μ.real {f : Perfect E | ¬SimpleEnds owner f.val}
  have eq : bad=1-P := by
    change μ.real ({f : Perfect E | SimpleEnds owner f.val}ᶜ)=_
    rw [measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
  have price := original_defect_union_price owner
  simp only [Nat.cast_sub (show 3≤Fintype.card E by omega),Nat.cast_sub (show 1≤Fintype.card E by omega),Nat.cast_ofNat,Nat.cast_one] at price
  change bad≤T/(L-1)+(∑ z : OrderedDistinct V,A z.1*A z.2.val)/((L-3)*(L-1)) at price
  have h1 : L/2≤L-1 := by linarith only [L6]
  have h3 : L/2≤L-3 := by linarith only [L6]
  have hp : 0<L/2 := by positivity
  have den := mul_le_mul h3 h1 hp.le (hp.trans_le h3).le
  have pair := (off_diagonal_mass A positive).trans c2
  have pay := price.trans (add_le_add (div_le_div₀ Cn size hp h1)
    (div_le_div₀ (sq_nonneg C) pair (mul_pos hp hp) den))
  have scaled : bad≤(2*C+4*C^2)/L := by
    apply pay.trans
    apply (le_div_iff₀ lp).mpr
    have id : (C/(L/2)+C^2/(L/2*(L/2)))*L=2*C+4*C^2/L := by field_simp; ring
    rw [id]; exact add_le_add_left (div_le_self (by positivity) one) _
  have half : 1/2≤P := by rw [eq] at scaled; linarith only [scaled,(div_le_iff₀ lp).mpr (show 2*C+4*C^2≤1/2*L by linarith only [large])]
  have pp : 0<P := by linarith only [half]
  have p1 : P≤1 := measureReal_le_one
  have inv : (1-P)/P≤2*(1-P) := (div_le_iff₀ pp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right half (sub_nonneg.mpr p1)])
  have id : 1-P⁻¹= -((1-P)/P) := by field_simp
  have lower := one_sub_inv_le_log_of_pos pp
  rw [id] at lower
  have upper := log_nonpos pp.le p1
  have νn := div_nonneg tn lp.le
  have νprice : (T/L)^2≤C^2/L := by
    rw [div_pow]
    apply div_le_div₀ (sq_nonneg C) c2 lp
    nlinarith only [mul_le_mul_of_nonneg_left one lp.le]
  rw [eq] at scaled
  apply abs_le.mpr
  constructor
  · have twice := mul_le_mul_of_nonneg_left scaled (by norm_num : (0:ℝ)≤2)
    have budget : 2*((2*C+4*C^2)/L)≤9*(C+C^2)/L := by
      rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith only [Cn,sq_nonneg C]) lp.le
    linarith only [twice,budget,lower,inv,νn,sq_nonneg (T/L)]
  · have a := div_le_div_of_nonneg_right size lp.le
    have budget : (C/L)/2+(C^2/L)/4≤9*(C+C^2)/L := by
      rw [show (C/L)/2+(C^2/L)/4=(C/2+C^2/4)/L by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [Cn,sq_nonneg C]) lp.le
    linarith only [upper,νprice,a,budget]
end GTAll.Enumeration
