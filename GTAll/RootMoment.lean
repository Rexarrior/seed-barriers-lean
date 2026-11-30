import GTAll.RootResponse

namespace GTAll.Service
open Finset MeasureTheory GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Unconditional direct-root second moment paid once per original
    component, with no upper-success conditioning. Both forced graphs
    keep all the same other undirected edges. -/
theorem direct_root_moment (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (t : ℝ) (deadline : M.deadline=some t)
    {p A : ℝ} (hp : 0<p) (h1 : p<1) (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹ ≤ A) :
    let I := randomEdges M.slow
    (∑ e : {i // i∈I},p*(1-p)*GTAll.Revealment.expect (fun _ => p)
      (fun b => (∑ c,rootWeight M order (liftFree I (Function.update b e true)) e.val t p c)^2)) ≤
      A^2*M.serviceCap*p*(∑ c : C,((members M c).card:ℝ)^3) := by
  let I := randomEdges M.slow
  let Q (y : Bits {i // i∈I}) := bundles M ∅ ∅ (liftFree I y) M.serviceCap (initial order ∅)
  let J (i : {j // j∈I}) (y : Bits {i // i∈I}) := (∑ c,rootWeight M order (liftFree I y) i.val t p c)^2
  let cost (y : Bits {i // i∈I}) := A^2*∑ c,if enters (Q y) c then ((members M c).card:ℝ)^2 else 0
  have charge (y) : (∑ i : {j // j∈I},if y i then J i y else 0) ≤ cost y := by
    have h := physical_root_cost M g order unique fixed complete scan (liftFree I y) I t deadline hp.le h1 limit
    rw [←sum_attach] at h
    simpa [J,liftFree,Q,cost] using h
  have all := integrate_witness_cost hp h1 univ J cost charge
  let orig := cube (fun _ : {i // i∈I} => p) (fun _ => ⟨hp,h1⟩)
  have entry (c : C) : GTAll.Revealment.expect (fun _ => p) (fun y => if enters (Q y) c then (1:ℝ) else 0)
       ≤ M.serviceCap*p*(members M c).card := by
    let E : Set (Bits {i // i∈I}) := {y | enters (Q y) c}
    have law : orig.real E = GTAll.Revealment.expect (fun _ => p) (fun y => if enters (Q y) c then (1:ℝ) else 0) := by
      change _=GTAll.Revealment.expect (fun _ => p) (E.indicator (fun _ => (1:ℝ)))
      rw [←cube_integral (fun _ => p) (fun _ => ⟨hp,h1⟩),integral_indicator (MeasurableSet.of_discrete),setIntegral_const]
      simp [orig]
    rw [←law]
    have ext0 (y : Edges V) : GTAll.Energy.exterior (∅ : Finset (Sym2 V)) y=y := by funext i; simp [GTAll.Energy.exterior,splice]
    simpa [orig,E,Q,I,simulation,removed,incident,ext0] using component_entry_probability M g order unique fixed (∅,∅) c hp h1
  have pull (k : ℝ) (f : Bits {i // i∈I} → ℝ) :
      GTAll.Revealment.expect (fun _ => p) (fun y => k*f y)=k*GTAll.Revealment.expect (fun _ => p) f := by
    simp only [GTAll.Revealment.expect,mul_sum]; apply sum_congr rfl; intro y _; ring
  have costBound : GTAll.Revealment.expect (fun _ => p) cost ≤
        A^2*M.serviceCap*p*(∑ c : C,((members M c).card:ℝ)^3) := by
    unfold cost
    rw [pull,finite_expect_sum,show A^2*(M.serviceCap:ℝ)*p = A^2*(M.serviceCap*p) by ring,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_sum]
    apply sum_le_sum; intro c _
    let z : ℝ := (members M c).card
    have re (y) : (if enters (Q y) c then z^2 else 0) = z^2*(if enters (Q y) c then 1 else 0) := by split <;> simp_all
    change GTAll.Revealment.expect (fun _ => p) (fun y => if enters (Q y) c then z^2 else 0) ≤ _
    simp_rw [re]
    rw [pull]
    exact (mul_le_mul_of_nonneg_left (entry c) (sq_nonneg z)).trans_eq (by dsimp only [z]; ring)
  have nonneg : 0≤GTAll.Revealment.expect (fun _ => p) cost := sum_nonneg (fun y _ =>
    mul_nonneg (mass_nonnegative _ (fun _ => ⟨hp,h1⟩) y) (mul_nonneg (sq_nonneg _) (sum_nonneg
      (fun c _ => by split <;> positivity))))
  exact all.trans (((mul_le_mul_of_nonneg_right (show 1-p≤1 by linarith) nonneg).trans_eq (one_mul _)).trans costBound)

end GTAll.Service
