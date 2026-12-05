import GTAll.PrescribedRegularStablePairingDensity
import GTAll.EnumerationGraphEventConditioning
namespace GTAll.Prescribed
open Finset MeasureTheory Real GTAll.Pairing GTAll.Enumeration GTAll.Clocks GTAll.GraphPorts
open Classical

/-- Graph-only event, quantified over every threshold assignment below the
cap and every seed identity. Its failure permits a full-closure conclusion
for all these assignments simultaneously. -/
def regularResidualAt (n d cap m : ℕ) : Set (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n)) :=
  {G | ∃ R : Fin n → ℕ, (∀ x,R x≤cap) ∧ ∃ S : Finset (Fin n),
    (GTAll.closure G.val R S)ᶜ.Nonempty ∧ (GTAll.closure G.val R S)ᶜ.card=m}

/-- Direct bound under the uniform labelled simple regular graph itself,
using the actual simplicity lower bound and the genuine original matching.
The exceptional graph event is independent of the particular seed law. -/
theorem uniform_regular_residual_fixed_size (n d cap m : ℕ) (dc : 1≤d) (cp : 1≤cap)
    (sparse : 320*d^2≤n*d)
    [Nonempty (Perfect (Fin n × Fin d))]
    [Fintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [Nonempty (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [MeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))]
    [DiscreteMeasurableSpace (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))] :
    let Q := (PMF.uniformOfFintype (DegreeGraphs (Prod.fst : Fin n × Fin d → Fin n))).toMeasure
    let k := (m*(d+1-cap))/2
    Q.real (regularResidualAt n d cap m) ≤ exp (24*(d:ℝ)^2)*
      ((n.choose m:ℝ)*((m*d).choose (2*k):ℝ)*(((2*k:ℕ):ℝ)/((n:ℝ)*d))^k) := by
  classical
  intro Q k
  let E := Fin n × Fin d
  let owner : E → Fin n := Prod.fst
  letI : MeasurableSpace (Perfect E) := ⊤
  letI : DiscreteMeasurableSpace (Perfect E) := ⟨fun _ => trivial⟩
  let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
  let U (X : Finset (Fin n)) := X ×ˢ (univ : Finset (Fin d))
  let cost := {f : Perfect E | ∃ X : Finset (Fin n),X.card=m ∧ 2*k≤((U X).filter (fun w => (f.val w).1∈X)).card}
  have ports_bound (x : E) : (ports owner x).card≤d := by
    have b : (ports owner x).card≤(univ : Finset (Fin d)).card := by
      apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
      intro a ha b hb eq
      have equal (z : E) (hz : z∈ports owner x) : owner z=owner x := by
        simpa only [ports,mem_filter,mem_univ,true_and] using hz
      exact Prod.ext ((equal a ha).trans (equal b hb).symm) eq
    simpa only [card_univ,Fintype.card_fin] using b
  have simpCost := uniform_simple_lower (E:=E) owner dc ports_bound
    (by simpa only [E,Fintype.card_prod,Fintype.card_fin] using sparse)
  have support : 2*k≤m*(d+1-cap) := by dsimp only [k]; omega
  have room := support.trans (Nat.mul_le_mul_left m (by omega : d+1-cap≤d))
  have cover := original_uniform_graph_event_price owner (regularResidualAt n d cap m) cost (by
    intro G bad f
    obtain ⟨R,hR,S,non,sz⟩ := bad
    let g : Perfect E := ⟨f.val,f.property.1⟩
    have adj (w : E) : G.val.Adj w.1 (g.val w).1 := (f.property.2.2 _ _).mpr ⟨w,rfl,rfl⟩
    have dense := regular_stable_matching_density n d cap g f.property.2.1 G.val adj R hR S non
    exact ⟨(GTAll.closure G.val R S)ᶜ,sz,support.trans (sz ▸ dense.2)⟩)
  have lower := (mul_le_mul_of_nonneg_left simpCost (measureReal_nonneg (μ:=Q) (s:=regularResidualAt n d cap m))).trans cover
  have all := lower.trans (regular_internal_witness_price n d m k room)
  have paid := (le_div_iff₀ (exp_pos (-24*(d:ℝ)^2))).mpr all
  apply paid.trans_eq
  rw [show (-24*(d:ℝ)^2) = -(24*(d:ℝ)^2) by ring,exp_neg,div_inv_eq_mul,mul_comm]
end GTAll.Prescribed
