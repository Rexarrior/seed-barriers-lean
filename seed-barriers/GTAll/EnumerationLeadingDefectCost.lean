import GTAll.EnumerationError
import GTAll.EnumerationDoubleEdgeMoment
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.GraphPorts GTAll.Pairing

/-- Removing the diagonal in the exact count of pairs of parallel edges
costs precisely the sum of the squared single-vertex factorial masses. -/
theorem ordered_distinct_mass_eq {V : Type*} [Fintype V] [DecidableEq V] (A : V → ℝ) :
    (∑ z : OrderedDistinct V,A z.1*A z.2.val)=(∑ v,A v)^2-∑ v,(A v)^2 := by
  classical
  rw [Fintype.sum_sigma,sq,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  change (∑ j : {u : V // u≠v},A v*A j.val)=A v*(∑ j,A j)-A v^2
  rw [←mul_sum]
  have split := Fintype.sum_subtype_add_sum_subtype (fun u : V => u≠v) A
  have small : (∑ j : {u : V // ¬u≠v},A j.val)=A v := by
    let i : {u : V // ¬u≠v} := ⟨v,not_not.mpr rfl⟩
    exact (sum_eq_single i (fun j _ ne => (ne (Subtype.ext (not_not.mp j.property))).elim)
      (fun h => (h (mem_univ i)).elim)).trans rfl
  rw [small] at split
  rw [←split]; ring

/-- For every list, without bounded factorial mass, the *mean* total
defect intensity already has the two McKay-Wormald leading terms.
This calculation does not infer the probability of no defects. -/
theorem leading_intensity_error {L d T Q : ℝ} (many : 6≤L) (one : 1≤d)
    (t0 : 0≤T) (tmax : T≤L*d) (q0 : 0≤Q) (qmax : Q≤L*d^3) :
    |T/(2*(L-1))+(T^2-Q)/(4*(L-3)*(L-1))-(T/L)/2-(T/L)^2/4|≤6*d^3/L := by
  let n := T/L
  let f := (L-3)*(L-1)
  have lp : 0<L := by linarith
  have dp : 0<d := zero_lt_one.trans_le one
  have la : 0<L-1 := by linarith
  have lb : 0<L-3 := by linarith
  have fp : 0<f := mul_pos lb la
  have nn : 0≤n := div_nonneg t0 lp.le
  have nd : n≤d := (div_le_iff₀ lp).mpr (tmax.trans_eq (mul_comm _ _))
  have sq := pow_le_pow_left₀ nn nd 2
  have d2 : d≤d^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr one)]
  have d3 : d^2≤d^3 := by nlinarith only [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr one)]
  have den : L^2≤4*f := by
    have h := mul_le_mul (show L/2≤L-3 by linarith) (show L/2≤L-1 by linarith) (half_pos lp).le lb.le
    dsimp only [f]; linarith only [h]
  have loop : n/(2*(L-1))≤d^3/L := by
    rw [div_le_div_iff₀ (by positivity) lp]
    calc n*L ≤ d^3*L := mul_le_mul_of_nonneg_right (nd.trans (d2.trans d3)) lp.le
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : L≤2*(L-1)) (pow_nonneg dp.le _)
  have top : |n^2*(4*L-3)-Q|≤5*d^3*L := by
    have m := mul_le_mul (sq.trans d3) (by linarith only : 4*L-3≤4*L)
      (by linarith only [many] : 0≤4*L-3) (pow_nonneg dp.le 3)
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg n) (by linarith)),abs_of_nonneg q0]
    linarith only [m,qmax]
  have dbl : |(n^2*(4*L-3)-Q)/(4*f)|≤5*d^3/L := by
    rw [abs_div,abs_of_pos (show 0<4*f by positivity),div_le_div_iff₀ (by positivity) lp]
    exact (mul_le_mul_of_nonneg_right top lp.le).trans
      ((by ring : 5*d^3*L*L=5*d^3*L^2).trans_le (mul_le_mul_of_nonneg_left den (by positivity)))
  have eq : T/(2*(L-1))+(T^2-Q)/(4*(L-3)*(L-1))-(T/L)/2-(T/L)^2/4 =
      n/(2*(L-1))+(n^2*(4*L-3)-Q)/(4*f) := by
    dsimp only [n,f]; field_simp [lp.ne',la.ne',lb.ne']; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (div_nonneg nn (by positivity))]
  exact (add_le_add loop dbl).trans_eq (by ring)
end GTAll.Enumeration
