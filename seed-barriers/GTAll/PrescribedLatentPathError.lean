import GTAll.PrescribedBrownianPhysicalWallPrices
import GTAll.PrescribedWindowHeightDecomposition
namespace GTAll.ClockMargins
open Set Finset Real MeasureTheory GTAll.Clocks GTAll.ClockQueue

/-- Uniform real-time comparison of the printed latent numerator M exp(-2u)-H(u)
against the ordinary row fluctuation plus deterministic drift, including
times after extinction and with the seed identity held fixed. -/
theorem latent_numerator_path_error {n k : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (S : Finset (Fin n)) {d W R u σ ε : ℝ}
    (dp : 0<d) (cap : ∀ i,(j i:ℝ)≤2*d) (width : ∀ i,|(j i:ℝ)-d|≤W)
    (thin : ν.real {1}*d≤1) (rn : 0≤R) (up : 0<u) (sp : 0<σ) (ep : 0<ε)
    (g : ℝ → ℝ) (seedSmall : 2*S.card*(W+6*d*(R*u)+4*d^3*(R*u)^2)/σ<ε)
    (drift : ∀ s∈Icc 0 R,|testDrift (k:=k) j (fun _ => ν) S.card (s*u)/σ-g s|<ε) :
    let P := Measure.pi (fun i => clockRowLaw (j i) ν)
    let X w (s : ℝ) := ((endCount k:ℝ)*exp (-2*(s*u))-∑ i,nonseedRow j S (s*u) i (w i))/σ
    let Y w (s : ℝ) := ordinaryField j S ν (s*u) w/σ+g s
    P.real {w | ∃ s∈Icc 0 R,3*ε≤|X w s-Y w s|}≤1024*n*(d+d^4*(R*u))*(R*u)/(ε*σ)^2 := by
  intro P X Y
  let r := R*u
  have rp := mul_nonneg rn up.le
  let bad := {w | ∃ t∈Icc 0 r,ε≤|residualField j S ν t w/σ|}
  have paid := closed_residual_crossing_price j S ν dp cap rp ep sp
  apply (le_trans ?_ paid)
  apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [physical_latent_height_decomposition j ν zero] with w decomposition
  rintro ⟨s,hs,large⟩
  have time : s*u∈Icc 0 r := ⟨mul_nonneg hs.1 up.le,mul_le_mul_of_nonneg_right hs.2 up.le⟩
  refine ⟨s*u,time,?_⟩
  let y := (inactiveProfile j (fun _ => ν) S (s*u)-meanProfile j (fun _ => ν) S.card (s*u))/σ
  let z := residualField j S ν (s*u) w/σ
  let D := testDrift (k:=k) j (fun _ => ν) S.card (s*u)/σ-g s
  have identity : X w s-Y w s=D+z-y := by
    dsimp only [X,Y,D,y,z,testDrift]
    rw [decomposition S (s*u)]
    ring
  have dy := (div_le_div_of_nonneg_right (deterministic_seed_profile j ν zero S dp rp cap width thin (s*u) time) sp.le).trans_lt seedSmall
  rw [←abs_of_pos sp,←abs_div] at dy
  rw [identity] at large
  have tri := (abs_sub (D+z) y).trans (add_le_add_right (abs_add_le D z) _)
  change |y|<ε at dy
  have dr : |D|<ε := drift s hs
  change ε≤|z|
  linarith only [large,tri,dy,dr]
end GTAll.ClockMargins
