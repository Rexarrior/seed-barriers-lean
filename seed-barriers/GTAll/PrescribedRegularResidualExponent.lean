import GTAll.PrescribedRegularOriginalBadSet
import GTAll.PrescribedRegularDenseEntropy
namespace GTAll.Prescribed
open Finset MeasureTheory Real GTAll.Pairing GTAll.Enumeration GTAll.Clocks GTAll.GraphPorts
open Classical

/-- Uniform explicit residual-size tail at threshold cap floor((1-e)d)
on the actual simple regular graph. The argument is independent of any
spectral estimate, and applies at once to every permitted seed set. -/
theorem uniform_regular_residual_exponent (n d m : ℕ) (ε : ℝ) (ep : 0<ε) (eu : ε<1)
    (dp : 0<d) (mp : 0<m) (mn : m≤n) (sparse : 320*d^2≤n*d)
    (large : 12≤ε*(d:ℝ)) (positiveCap : 1≤⌊(1-ε)*(d:ℝ)⌋₊)
    (entropy : 2*(1+log 2)≤(ε/4)*log ((n:ℝ)/m))
    [Nonempty (Perfect (Fin n × Fin d))]
    [Fintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [Nonempty (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [MeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [DiscreteMeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))] :
    let Q := (PMF.uniformOfFintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))).toMeasure
    let cap := ⌊(1-ε)*(d:ℝ)⌋₊
    Q.real (regularResidualAt n d cap m)≤exp (24*(d:ℝ)^2-(ε/8)*d*m*log ((n:ℝ)/m)) := by
  intro Q cap
  let h := d+1-cap
  let k := m*h/2
  have dn : 0≤(d:ℝ) := Nat.cast_nonneg _
  have pos : (1:ℝ)≤m := by exact_mod_cast mp
  have lo : (cap:ℝ)≤(1-ε)*d := Nat.floor_le (mul_nonneg (sub_nonneg.mpr eu.le) dn)
  have hc : cap≤d := by
    exact_mod_cast lo.trans (by nlinarith only [mul_nonneg ep.le dn] : (1-ε)*(d:ℝ)≤d)
  have height : ε*(d:ℝ)≤(h:ℝ) := by
    change ε*(d:ℝ)≤((d+1-cap:ℕ):ℝ)
    rw [Nat.cast_sub (by omega : cap≤d+1),Nat.cast_add,Nat.cast_one]
    linarith only [lo]
  have hn : h≤d := by dsimp only [h]; omega
  have room : 2*k≤m*d := (show 2*k≤m*h by dsimp only [k]; omega).trans (Nat.mul_le_mul_left m hn)
  have floor : (m:ℝ)*h≤2*(k:ℝ)+1 := by
    exact_mod_cast (show m*h≤2*k+1 by dsimp only [k]; omega)
  have rank : ε/4*(d:ℝ)*m≤(k:ℝ)-m := by
    nlinarith only [mul_le_mul_of_nonneg_left height (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α:=ℝ) m),floor,pos]
  have estimate := regular_dense_entropy_price n d m k mp mn dp room (div_nonneg ep.le (by norm_num)) rank entropy
  have raw := uniform_regular_residual_fixed_size n d cap m dp positiveCap sparse
  apply raw.trans ((mul_le_mul_of_nonneg_left estimate (exp_pos _).le).trans_eq ?_)
  rw [←exp_add]
  congr 1
  ring
end GTAll.Prescribed
