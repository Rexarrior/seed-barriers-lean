import GTAll.PrescribedBrownianStoppedComparison
import GTAll.PrescribedBrownianStoppedErrorPrices
import GTAll.PrescribedWindowUniformSeedProfile
import GTAll.PrescribedOuterSeedMixture
namespace GTAll.ClockMargins
open Set Finset Real MeasureTheory GTAll.Clocks GTAll.ClockQueue
local instance stopWallMeas (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance stopWallDisc (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Two finite walls for the original stopped queue with explicit probability
errors. The only comparisons supplied are deterministic bounds on the
input list, seed count, and deterministic physical drift. -/
theorem original_brownian_stopped_wall_prices {n k : ℕ} [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (jp : ∀ i,0<j i)
    {d W R u σ ε : ℝ} (dp : 0<d) (cap : ∀ i,(j i:ℝ)≤2*d) (width : ∀ i,|(j i:ℝ)-d|≤W)
    (thin : ν.real {1}*d≤1) (rn : 0≤R) (up : 0<u) (sp : 0<σ) (ep : 0<ε) (smallTime : R*u≤1)
    (g : ℝ → ℝ) (seedSmall : 2*a*(W+6*d*(R*u)+4*d^3*(R*u)^2)/σ<ε/2)
    (drift : ∀ s∈Icc 0 R,|testDrift (k:=k) j (fun _ => ν) a (s*u)/σ-g s|<ε) :
    let P := inputLaw j (fun _ => ν) a ha
    let A (z : ClockInput j) (s : ℝ) := g s+ordinaryField j z.1.1 ν (s*u) (fun i => (z.2 i,z.1.2 i))/σ
    let pass := {z | R*u<stopped idx z}
    let error := (2*exponentialSquarePrice*(16*exp (4*(1:ℝ)))^2)*((endCount k:ℝ)*(R*u)+1)/(ε*σ)^2+
      1024*n*(d+d^4*(R*u))*(R*u)/(ε/2*σ)^2
    P.real {z | ∀ s∈Icc 0 R,3*ε<A z s}≤P.real pass+error ∧
      P.real pass≤P.real {z | ∀ s∈Icc 0 R,-3*ε<A z s}+error := by
  intro P A pass error
  let J := Measure.pi (fun i => clockRowLaw (j i) ν)
  let U := seeds a ha
  letI : IsProbabilityMeasure U := by dsimp only [U]; infer_instance
  let r := R*u
  have rp : 0≤r := mul_nonneg rn up.le
  let F := {z | ∃ t∈Icc 0 r,t≤stopped idx z ∧ ε≤|originalFreeDeviation idx z t/σ|}
  let V (S : Finset (Fin n)) := {w | ∃ t∈Icc 0 r,ε/2≤|residualField j S ν t w/σ|}
  let Z := {z : ClockInput j | (fun i => (z.2 i,z.1.2 i))∈V z.1.1}
  let q := 1024*n*(d+d^4*r)*r/(ε/2*σ)^2
  have hz : P.real Z≤q := by
    change P.real {z | (fun i => (z.2 i,z.1.2 i))∈V z.1.1}≤_
    rw [original_clock_seed_outer_mixture j ν a ha V]
    have single (S : Finset (Fin n)) : J.real (V S)≤q := closed_residual_crossing_price j S ν dp cap rp (half_pos ep) sp
    apply (sum_le_sum (s:=univ) (fun S _ => mul_le_mul_of_nonneg_left (single S) (measureReal_nonneg (μ:=U) (s:={S})))).trans_eq
    rw [←sum_mul,sum_measureReal_singleton]
    simp
  have hf := closed_stopped_free_price j idx (fun _ => ν) a ha rp smallTime ep sp
  let Y (z : ClockInput j) (s : ℝ) := residualField j z.1.1 ν (s*u) (fun i => (z.2 i,z.1.2 i))-
      (inactiveProfile j (fun _ => ν) z.1.1 (s*u)-meanProfile j (fun _ => ν) a (s*u))
  let E := {z | ∃ s∈Icc 0 R,s*u≤stopped idx z ∧ (ε≤|originalFreeDeviation idx z (s*u)/σ| ∨
      ε≤|Y z s/σ| ∨ ε≤|testDrift (k:=k) j (fun _ => ν) a (s*u)/σ-g s|)}
  have card := (original_seed_row_coordinates j ν a ha).quasiMeasurePreserving.tendsto_ae
    ((Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=J)).tendsto_ae (seeds_card_ae (V:=Fin n) a ha))
  have inc : E≤ᵐ[P] (F∪Z : Set (ClockInput j)) := by
    filter_upwards [card] with z hc
    change z.1.1.card=a at hc
    rintro ⟨s,hs,alive,large⟩
    have hs' : s*u∈Icc 0 r := ⟨mul_nonneg hs.1 up.le,mul_le_mul_of_nonneg_right hs.2 up.le⟩
    rcases large with free|diff|wrong
    · exact Or.inl ⟨s*u,hs',alive,free⟩
    · right
      refine ⟨s*u,hs',?_⟩
      have bound := deterministic_seed_profile j ν zero z.1.1 dp rp cap width thin (s*u) hs'
      rw [hc] at bound
      have dev := (div_le_div_of_nonneg_right bound sp.le).trans_lt seedSmall
      rw [←abs_of_pos sp,←abs_div] at dev
      have tri := abs_sub (residualField j z.1.1 ν (s*u) (fun i => (z.2 i,z.1.2 i))/σ)
        ((inactiveProfile j (fun _ => ν) z.1.1 (s*u)-meanProfile j (fun _ => ν) a (s*u))/σ)
      dsimp only [Y] at diff
      rw [sub_div] at diff
      linarith only [diff,tri,dev]
    · exact ((not_le_of_gt (drift s hs)) wrong).elim
  have paid : P.real E≤error := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae inc)).trans
    ((measureReal_union_le F Z).trans (add_le_add hf hz))
  have h := original_brownian_stopped_comparison j idx ν zero a ha ap jp R u σ ε up sp g
  exact ⟨h.1.trans (add_le_add_left paid _),h.2.trans (add_le_add_left paid _)⟩
end GTAll.ClockMargins
