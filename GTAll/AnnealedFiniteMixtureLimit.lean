import GTAll.SeedMixtureBound
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace GTAll.ERCenter
open MeasureTheory Filter Topology Finset GTAll.Clocks

/-- Diagonal selection of a worst seed preserves convergence over
triangular finite seed spaces and allows any independent mixing weights. -/
theorem triangular_finite_mixture_limit {I Ω : ℕ → Type*}
    [∀ n,Fintype (I n)] [∀ n,Nonempty (I n)] [∀ n,MeasurableSpace (I n)]
    [∀ n,MeasurableSingletonClass (I n)] [∀ n,MeasurableSpace (Ω n)]
    (θ : ∀ n,Measure (I n)) (P : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (θ n)] [∀ n,IsProbabilityMeasure (P n)]
    (E : ∀ n,I n → Set (Ω n)) (meas : ∀ n s,MeasurableSet (E n s))
    (joint : ∀ n,MeasurableSet {z : I n × Ω n | z.2∈E n z.1})
    (v : ℝ) (fixed : ∀ s : ∀ n,I n,Tendsto (fun n => (P n).real (E n (s n))) atTop (𝓝 v)) :
    Tendsto (fun n => ((θ n).prod (P n)).real {z : I n × Ω n | z.2∈E n z.1}) atTop (𝓝 v) := by
  classical
  let diff (n : ℕ) (i : I n) := dist ((P n).real (E n i)) v
  have maxes n : ∃ i : I n,∀ j : I n,diff n j≤diff n i := by
    obtain ⟨i,_,h⟩ := Finset.exists_max_image (univ : Finset (I n)) (diff n) univ_nonempty
    exact ⟨i,fun j => h j (mem_univ j)⟩
  choose s h using maxes
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [Metric.tendsto_nhds.mp (fixed s) (ε/2) (half_pos ep)] with n small
  have near i : |(P n).real (E n i)-v|<ε/2 := (h n i).trans_lt small
  let A := {z : I n × Ω n | z.2∈E n z.1}
  have ub := finite_mixture_bound (θ n) (P n) (E n) (c:=v+ε/2)
    (fun i => by linarith only [(abs_lt.mp (near i)).2])
  have lb := finite_mixture_bound (θ n) (P n) (fun i => (E n i)ᶜ) (c:=1-v+ε/2)
    (fun i => by rw [measureReal_compl (meas n i),measureReal_univ_eq_one]; linarith only [(abs_lt.mp (near i)).1])
  change ((θ n).prod (P n)).real A≤v+ε/2 at ub
  change ((θ n).prod (P n)).real Aᶜ≤1-v+ε/2 at lb
  rw [measureReal_compl (joint n),measureReal_univ_eq_one] at lb
  change |((θ n).prod (P n)).real A-v|<ε
  rw [abs_lt]
  constructor <;> linarith only [ep,lb,ub]

end GTAll.ERCenter
