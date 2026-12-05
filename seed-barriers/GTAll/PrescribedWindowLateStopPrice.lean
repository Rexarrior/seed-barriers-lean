import GTAll.PhysicalSigns
import GTAll.QueueConcentration
import GTAll.ClockTileBudget

namespace GTAll.ClockMargins
open MeasureTheory Real Set Finset GTAll.Clocks GTAll.ClockQueue
local instance lateStopSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance lateStopSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Both alternative vertex-variance budgets at all deterministic times.
The linear budget uses the actual threshold-one mass. -/
theorem window_vertex_budget {n : ℕ} (j : Fin n → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {d z : ℝ} (d1 : 1≤d) (zn : 0≤z) (thin : ν.real {1}*d≤1) (cap : ∀ i,(j i:ℝ)≤2*d) :
    varianceBudget j (fun _ => ν) (2*d) z≤min (n*(2*d)^2) (n*(10*d^2*z+8*d^4*z^2)) := by
  have dp := zero_lt_one.trans_le d1
  have row (i) : varianceTerm (j i) ν z≤10*d^2*z+8*d^4*z^2 := by
    have cube := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (cap i) 3)
      (show 0≤ν.real {1} from measureReal_nonneg)
    have small := mul_le_mul_of_nonneg_right thin (show 0≤8*d^2 by positivity)
    have first : ν.real {1}*(j i:ℝ)^3≤8*d^2 := by nlinarith only [cube,small]
    have second : (j i:ℝ)≤2*d^2 := (cap i).trans (by nlinarith only [mul_le_mul_of_nonneg_left d1 dp.le])
    have four := pow_le_pow_left₀ (Nat.cast_nonneg _) (cap i) 4
    dsimp only [varianceTerm]
    nlinarith only [mul_le_mul_of_nonneg_right first zn,mul_le_mul_of_nonneg_right second zn,
      mul_le_mul_of_nonneg_right four (sq_nonneg z)]
  unfold varianceBudget
  simp only [Fintype.card_fin]
  apply min_le_min le_rfl
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => row i)

/-- Exponential price for actual extinction on a closed interval.
It includes both grid terms and the stopped free-end tail under the
single original input law used for all times. -/
theorem original_late_interval_exponential_price {n k : ℕ} [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (jp : ∀ i,0<j i)
    {l r d e : ℝ} (d1 : 1≤d) (ln : 0≤l) (lr : l≤r) (ep : 1≤e) (cap : ∀ i,(j i:ℝ)≤2*d)
    (thin : ν.real {1}*d≤1) (margin : ∀ u∈Icc l r,4*e+1<testDrift (k:=k) j (fun _ => ν) a u) :
    let P := inputLaw j (fun _ => ν) a ha
    let M := (endCount k:ℝ)
    let N := ⌈4*(r-l)*(n*(2*d)^2)/e⌉₊+1
    let z := hitProb r
    let V := min (n*(2*d)^2) (n*(10*d^2*z+8*d^4*z^2))
    P.real {w | stopped idx w∈Icc l r} ≤
      2*exp (-(e^2)/(2*(4*exp (4*r)*M*r+2*exp (2*r)*e/3)))+
      2*N*(exp (-(e^2)/(2*(V+(2*d)*e/3)))+
        (if a=n then 0 else exp (-(e^2)/(2*a*(2*d)^2)))) := by
  intro P M N z V
  have positive (_ : Fin n) : ∀ᵐ j ∂ν,0<j := by
    rw [ae_iff]; change ν {j | ¬0<j}=0
    rw [show {j : ℕ | ¬0<j}={0} by ext j; simp]
    exact ((ENNReal.toReal_eq_zero_iff _).mp zero).resolve_right (measure_ne_top _ _)
  have h := queue_concentration j (fun _ => ν) k idx ln lr (by positivity : 0<2*d) ep cap positive ap ha
  change P.real (deviation idx (fun _ => ν) a l r e)≤_ at h
  have incl : ∀ᵐ w ∂P,stopped idx w∈Icc l r → w∈deviation idx (fun _ => ν) a l r e := by
    filter_upwards [sample_signs j idx (fun _ => ν) a ha ap jp] with w signs
    intro mem
    refine ⟨_,mem,le_rfl,?_⟩
    rw [signs.2.2]
    have dpos := margin (stopped idx w) mem
    have neg : -1-testDrift (k:=k) j (fun _ => ν) a (stopped idx w)≤0 := by linarith
    rw [abs_of_nonpos neg]
    linarith
  apply (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae incl)).trans (h.trans ?_)
  simp only [Fintype.card_fin]
  have zn := (clock_time_hit (ln.trans lr)).1.1
  have paid := window_vertex_budget j ν d1 zn thin cap
  have base := variance_budget_nonneg j (fun _ => ν) zn (D:=2*d)
  have den : 0<2*(varianceBudget j (fun _ => ν) (2*d) z+(2*d)*e/3) := by
    have dp := zero_lt_one.trans_le d1
    have ee := zero_lt_one.trans_le ep
    positivity
  have replace : -(e^2)/(2*(varianceBudget j (fun _ => ν) (2*d) z+(2*d)*e/3))≤
      -(e^2)/(2*(V+(2*d)*e/3)) := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg _) den
    gcongr
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (exp_le_exp.mpr replace) _) (by positivity)) _

end GTAll.ClockMargins
