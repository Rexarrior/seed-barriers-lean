import GTAll.QuenchedOriginalCenterMatchLimit
import GTAll.QuenchedPrintedBudgetCoordinate
import GTAll.ReferenceOriginalWordWeak
namespace GTAll.Quenched
open MeasureTheory Filter Finset Set Topology Real GTAll.Marks GTAll.SeedCoupling GTAll.ERCenter GTAll.Service GTAll.GaussianLimit GTAll.Revealment GTAll.Rows
open scoped Classical
attribute [local instance] weakWordOrderSpace weakWordOrderDiscrete
attribute [local irreducible] wordReferenceLaw selectedCenter projectedCoefficients orderMixture
set_option maxHeartbeats 1500000

/-- The unmasked physical completed-word law at the manuscript's deterministic
budget and its actual ceiling service cap converges conditionally to N(0,c). -/
theorem printed_budget_physical_reference_weak {d : ℕ → ℝ} (c qmin L B κ x A K₀ : ℝ) (largeA : 20<A) (Kp : B≤K₀)
    (cp : 0<c) (qp : 0<qmin) (kp : 0<κ) (kq : κ<qmin)
    (large : 1+16*c/qmin<L/2) (Bp : 0<B) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (reach : 8*c*(L+1)≤B) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,IsProbabilityMeasure (μ n)]
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ qmin≤(ν n).real {2})
    (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (ord scan : ∀ n,Equiv.Perm (Fin n))
    (walk : ∀ n,∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) :
    let P := referenceEnvironmentLaw ν μ
    let l := environmentFilter P
    let N (i : EnvironmentPoint) := (i.1:ℝ)
    let D (i : EnvironmentPoint) := d i.1
    let q (i : EnvironmentPoint) := (ν i.1).real {2}
    let v (i : EnvironmentPoint) := projectedCoefficients c (D i) (q i) i
    let _k (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).1
    let F (i : EnvironmentPoint) := (selectedCenter (v i) (N i) (D i) B).2
    let G (i : EnvironmentPoint) := (graph i.2.2).induce {j | i.2.1 j=1}
    let g n := thresholdCDF (ν n)
    let C (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let wn (n : ℕ) := sqrt (n/((ν n).real {2}*(d n)^3))
    let budget n := min ⌊C n+x*wn n⌋₊ n
    let b (i : EnvironmentPoint) := budget i.1
    let w i := sqrt (N i/(q i*(D i)^3))
    let a i := (v i).secondCount*(D i/N i)^2*retainedMass (1+D i/N i*(v i).susceptibility)
      ((v i).susceptibility/N i*(b i)) ((D i/N i)^2*(v i).third) (F i)/w i
    let seed (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := imageSet
      (prefixTemplate (⟨b e,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (e.1+1))) perm
    let f (e : EnvironmentPoint) := ⌈K₀*N e/(q e*(D e)^4)⌉₊
    let law (e : EnvironmentPoint) (perm : Equiv.Perm (Fin e.1)) := wordReferenceLaw e.2.1 (G e) (seed e perm)
      (fun _ => 0) (ord e.1) (scan e.1) (walk e.1 e.2.1 (G e))
      (f e) ⌊F e⌋₊ ((μ e.1).real {true}) measureReal_le_one (a e)
    Tendsto (fun e : EnvironmentPoint => if referenceGoodEvent c A (D e) (q e) e then
      orderMixture (PMF.uniformOfFintype (Equiv.Perm (Fin e.1))).toMeasure (law e)
      else (⟨Measure.dirac 0,inferInstance⟩ : ProbabilityMeasure ℝ))
      l (𝓝 (⟨ProbabilityTheory.gaussianReal 0 ⟨c,cp.le⟩,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro P l N D q v k F G g C wn budget b w a seed f law
  have centers := original_empirical_center_matches_integer_window c qmin L B κ cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge
  have large' : 1+16*c/qmin<L := by linarith only [large,show 0≤16*c/qmin by positivity]
  have rounded := (printed_annealed_budget_coordinate x cp qp large' pos lower upper ν atoms).2
  have coord := rounded_budget_after_center_match P budget C wn k x rounded centers
  have close := coord.abs.eventually (gt_mem_nhds (lt_add_one |x|))
  have room : ∀ᶠ e in l,⌊F e⌋₊≤f e := by
    filter_upwards [original_cut_geometry cp qp Bp largeB pos lower upper ν μ (atoms.mono fun _ h => h.2.1) edge (atoms.mono fun _ h => h.2.2),
      (environment_index_tendsto P).eventually pos,(environment_index_tendsto P).eventually atoms] with e geom dp atom
    have dc : 0<(D e)^4 := pow_pos dp 4
    have qp' : 0<q e := qp.trans_le atom.2.2
    have small : q e*(D e)^4≤(D e)^4 := mul_le_of_le_one_left dc.le measureReal_le_one
    have cap : B*N e/(D e)^4≤K₀*N e/(q e*(D e)^4) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Kp (Nat.cast_nonneg _)) dc.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (Bp.le.trans Kp) (Nat.cast_nonneg _)) (mul_pos qp' dc) small)
    exact (Nat.floor_mono (geom.1.2.1.2.trans cap)).trans (Nat.floor_le_ceil _)
  exact original_word_conditional_weak cp qp Bp largeB pos lower upper ν μ (atoms.mono fun _ h => h.2.1) edge
    (atoms.mono fun _ h => h.2.2) (fun n _ _ => budget n) (fun n _ _ => min_le_right _ n) ord scan walk
    (fun _ _ _ _ _ => 0) (|x|+1) (close.mono fun _ h => h.le) A largeA f room
end GTAll.Quenched
