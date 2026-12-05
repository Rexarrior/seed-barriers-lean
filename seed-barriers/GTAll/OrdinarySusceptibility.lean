import GTAll.OrdinaryPathSum
import GTAll.ERMarkedVariance
import Mathlib.Algebra.GeomSum

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem path_shell_polynomial (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) {p : ℝ} (hp : 0≤p) :
    (∑ w : G.Path u v,p^w.val.length)≤
      ∑ k∈range (Fintype.card V),((G.finsetWalkLength k u v).card:ℝ)*p^k := by
  let A (k : ℕ) := univ.filter (fun w : G.Path u v => w.val.length=k)
  have partition : (∑ k∈range (Fintype.card V),∑ w∈A k,p^w.val.length)=∑ w : G.Path u v,p^w.val.length :=
    sum_fiberwise_of_maps_to (fun w _ => mem_range.mpr w.property.length_lt) _
  rw [←partition]
  apply sum_le_sum
  intro k _
  have card : (A k).card≤(G.finsetWalkLength k u v).card :=
    card_le_card_of_injOn Subtype.val (fun _ hw => SimpleGraph.mem_finsetWalkLength_iff.mpr (mem_filter.mp hw).2)
      Subtype.val_injective.injOn
  calc
    _ = ∑ _w∈A k,p^k := sum_congr rfl (fun _ hw => by rw [(mem_filter.mp hw).2])
    _ = ((A k).card:ℝ)*p^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (pow_nonneg hp k)

/-- Subcritical bound for the expected size of the actual ordinary
    component of a vertex. No external random-graph estimate is assumed. -/
theorem ordinary_root_susceptibility (n : ℕ) (R : V → ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (u : Ordinary R) (subcritical : Fintype.card (Ordinary R)*μ.real {true}<1) :
    let G (x : Address n V → Bool) := (graph x).induce {v | R v=1}
    (∫ x,((univ.filter (fun v => (G x).Reachable u v)).card:ℝ) ∂Measure.pi (fun _ : Address n V => μ))≤
      1/(1-Fintype.card (Ordinary R)*μ.real {true}) := by
  let G (x : Address n V → Bool) := (graph x).induce {v | R v=1}
  let T : SimpleGraph (Ordinary R) := ⊤
  let m := Fintype.card (Ordinary R)
  let P := Measure.pi (fun _ : Address n V => μ)
  let p := μ.real {true}
  let f (v : Ordinary R) := ({x | (G x).Reachable u v} : Set _).indicator (fun _ => (1:ℝ))
  have count (x) : ((univ.filter (fun v => (G x).Reachable u v)).card:ℝ)=∑ v,f v x := by
    simp only [f,Set.indicator_apply,Set.mem_setOf_eq]
    exact (sum_boole _ _).symm
  have prob (v) : (∫ x,f v x ∂P)=P.real {x | (G x).Reachable u v} := by
    rw [show f v=_ from rfl,integral_indicator MeasurableSet.of_discrete,setIntegral_const]; simp
  have hp : 0≤p := measureReal_nonneg
  change (∫ x,((univ.filter (fun v => (G x).Reachable u v)).card:ℝ) ∂P)≤_
  simp_rw [count]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ ≤ ∑ v : Ordinary R,∑ k∈range m,((T.finsetWalkLength k u v).card:ℝ)*p^k := by
      apply sum_le_sum; intro v _; rw [prob]
      exact (ordinary_two_point_bound n R μ u v).trans (path_shell_polynomial T u v hp)
    _ = ∑ k∈range m,(∑ v : Ordinary R,((T.finsetWalkLength k u v).card:ℝ))*p^k := by
      rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ k∈range m,((m:ℝ)*p)^k := by
      apply sum_le_sum; intro k _
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      exact_mod_cast walk_shell_bound T k u
    _ ≤ _ := by
      apply (le_div_iff₀ (sub_pos.mpr subcritical)).mpr
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg (mul_nonneg (Nat.cast_nonneg m) hp) m]

end GTAll.Quenched
