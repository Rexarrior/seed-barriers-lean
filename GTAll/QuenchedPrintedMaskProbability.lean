import GTAll.QuenchedCoordinateMaskLoss
import GTAll.QuenchedOriginalCenterMatchLimit
import GTAll.QuenchedPrintedBudgetCoordinate
namespace GTAll.Service
open MeasureTheory Finset Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Path
open GTAll.ERCenter GTAll.Rows
open Classical
local instance printedSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance printedSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
local instance (priority := 2000) printedFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
attribute [local irreducible] manuscriptDeadlineMask selectedCenter projectedCoefficients
set_option maxHeartbeats 1100000

/-- The six actual private tests pass jointly at the deterministic rounded
budget in eq:qc-center, for arbitrary fixed signed x. -/
theorem private_mask_at_printed_window_budget {d : ℕ → ℝ} (c qmin L B κ x A a₀ C C_m : ℝ) (Ap : 0<A) (ap : 0<a₀) (Cp : 0<C) (mp : 0<C_m)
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
    let H (e : EnvironmentPoint) := (graph e.2.2).induce {v | e.2.1 v=1}
    let q n := (ν n).real {2}
    let kH (e : EnvironmentPoint) := (selectedCenter (projectedCoefficients c (d e.1) (q e.1) e) e.1 (d e.1) B).1
    let g n := thresholdCDF (ν n)
    let center (n : ℕ) := height n (d n/n) (g n) (firstGridMax (height n (d n/n) (g n)) (cutoff L n (d n)))
    let w (n : ℕ) := sqrt (n/(q n*(d n)^3))
    let k n := min ⌊center n+x*w n⌋₊ n
    let σ (e : EnvironmentPoint) := seeds (V:=Fin e.1) (k e.1) (by simpa only [Fintype.card_fin] using min_le_right ⌊center e.1+x*w e.1⌋₊ e.1)
    let mask (e : EnvironmentPoint) (S : Finset (Fin e.1)) :=
      manuscriptDeadlineMask (graphModel e.2.1 (H e) S (fun _ => 0) (labelOrder (scan e.1))
        (graphWalk e.2.1 (H e) (walk e.1 e.2.1 (H e))) e.1 (e.1+1) none)
        (graphInitial e.2.1 (H e) S (labelOrder (ord e.1))) c (d e.1) (q e.1) B (4*(A+1)/(c/2)^2) a₀ C C_m (kH e)
    Tendsto (fun n => ∫ z,(σ ⟨n,z⟩).real {S | ¬mask ⟨n,z⟩ S} ∂P n) atTop (𝓝 0) := by
  intro P H q kH g center w k σ mask
  have matchCenter := original_empirical_center_matches_integer_window c qmin L B κ cp qp kp kq large Bp largeB reach pos lower upper ν μ atoms edge
  have large' : 1+16*c/qmin<L := by linarith only [large,show 0≤16*c/qmin by positivity]
  have rounded := (printed_annealed_budget_coordinate x cp qp large' pos lower upper ν atoms).2
  have coordinate := rounded_budget_after_center_match P k center w kH x rounded matchCenter
  have support : ∀ᶠ n in atTop,∀ᵐ v ∂ν n,0<v := by
    filter_upwards [atoms] with n ha
    have zero : ν n {0}=0 := (ENNReal.toReal_eq_zero_iff _).mp ha.1 |>.resolve_right (measure_ne_top _ _)
    exact ae_iff_of_countable.mpr fun v hv => Nat.pos_of_ne_zero (fun h => hv (h ▸ zero))
  exact actual_mask_at_convergent_original_coordinate cp qp Bp Ap ap Cp mp largeB pos lower upper ν μ
    (atoms.mono fun _ h => h.2.1) edge (atoms.mono fun _ h => h.2.2) support
    (fun n _ => k n) (fun n _ => min_le_right _ n) ord scan walk x coordinate
end GTAll.Service
