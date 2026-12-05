import GTAll.ResidualSimpleEdgePrice
namespace GTAll.Enumeration
open Finset GTAll.GraphPorts GTAll.Clocks MeasureTheory
open Classical
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The exceptional choices of oriented second edge occupy at most the
printed number of orientations, before any normalization by the residual size. -/
theorem residual_oriented_switch_exclusions (owner : E → V) (D : ℕ) (cap : ∀ v,(ownerRow owner v).card≤D)
    (f : Perfect E) (x : E) :
    (risky owner f x).card≤4*D+2*D^2 := by
  apply (risky_count owner f x D cap).trans
  nlinarith

/-- Any fixed list of previously exposed vertex pairs is avoided with
the stated price under the actual uniform residual simple-graph law. -/
theorem uniform_residual_forbidden_edge_price (owner : E → V) (D : ℕ) (cap : ∀ v,(ownerRow owner v).card≤D)
    (dp : 1≤D) (room : 16*D^2≤Fintype.card E) (F : Finset (V × V))
    [Fintype (DegreeGraphs owner)] [Nonempty (DegreeGraphs owner)]
    [MeasurableSpace (DegreeGraphs owner)] [DiscreteMeasurableSpace (DegreeGraphs owner)] :
    (PMF.uniformOfFintype (DegreeGraphs owner)).toMeasure.real {g | ∃ e∈F,g.val.Adj e.1 e.2}
      ≤2*F.card*(D:ℝ)^2/Fintype.card E := by
  let P := (PMF.uniformOfFintype (DegreeGraphs owner)).toMeasure
  let A (e : ↥F) := {g : DegreeGraphs owner | g.val.Adj e.val.1 e.val.2}
  have room' : 8*D^2<Fintype.card E := by nlinarith only [room,Nat.one_le_pow (n:=2) D (by omega)]
  have r : (16:ℝ)*D^2≤Fintype.card E := by exact_mod_cast room
  have pos : 0<(Fintype.card E:ℝ)-8*(D:ℝ)^2 := sub_pos.mpr (by exact_mod_cast room')
  have mass : 0<(Fintype.card E:ℝ) := by linarith only [pos,sq_nonneg (D:ℝ)]
  have pc v : Fintype.card (Port owner v)≤D := by simpa only [Port,Fintype.card_subtype,ownerRow] using cap v
  have each (e : ↥F) : P.real (A e)≤2*(D:ℝ)^2/Fintype.card E := by
    apply (uniform_residual_simple_edge_price owner D cap dp room' e.val.1 e.val.2).trans
    apply (div_le_div_iff₀ pos mass).mpr
    have product := Nat.mul_le_mul (pc e.val.1) (pc e.val.2)
    have rr : (Fintype.card (Port owner e.val.1):ℝ)*Fintype.card (Port owner e.val.2)≤(D:ℝ)^2 := by
      rw [sq];exact_mod_cast product
    linarith only [mul_le_mul_of_nonneg_right rr mass.le,mul_le_mul_of_nonneg_left r (sq_nonneg (D:ℝ))]
  have eq : {g : DegreeGraphs owner | ∃ e∈F,g.val.Adj e.1 e.2}=⋃ e,A e := by ext g;simp [A]
  rw [eq];apply (measureReal_iUnion_fintype_le (μ:=P) A).trans ((sum_le_sum (fun i _ => each i)).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul];ring
end GTAll.Enumeration
