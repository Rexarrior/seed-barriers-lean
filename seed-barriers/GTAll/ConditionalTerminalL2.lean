import GTAll.ConditionalTerminalMeanLimit

namespace GTAll.ERCenter
open MeasureTheory Filter Topology GTAll.Marks GTAll.Clocks
local instance errorSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance errorSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The exact L² error for the original graph, expressed using the
original one-trial law and an independent two-seed-trial law on that
same graph. All auxiliary durations and private array fillers are absent. -/
theorem true_terminal_error_identity {n : ℕ} (k : Fin (n+1)) (h : ℕ) (v : ℝ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let θ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let A (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := {S | h≤(closure (graph z.2) z.1 S).card}
    let q (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := conditionalTerminal k h (graph z.2) z.1
    (∫ z,(q z-v)^2 ∂P)=(P.prod (θ.prod θ)).real {z | z.2.1∈A z.1 ∧ z.2.2∈A z.1}
      -2*v*((θ.prod P).real {z | z.1∈A z.2})+v^2 := by
  intro θ P A q
  haveI : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  have iq : Integrable q P := (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun z => by change |θ.real (A z)|≤1; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have i2 : Integrable (fun z => (q z)^2) P := (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (show 0≤q z from measureReal_nonneg) (show q z≤1 from measureReal_le_one))
  have identity (z) : (q z-v)^2=(q z)^2-2*v*q z+v^2 := by ring
  simp_rw [identity]
  have isub : Integrable (fun z => (q z)^2-2*v*q z) P := i2.sub (iq.const_mul (2*v))
  rw [integral_add isub (integrable_const (v^2)),integral_sub i2 (iq.const_mul (2*v)),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  obtain ⟨one,two⟩ := original_terminal_moments k h ν μ
  rw [two,one]

/-- Both directions of the final transfer after the actual first moment
is known. No assumption about independence of the two marginal
success indicators is used. -/
theorem true_variance_limit_iff_pair (m s err : ℕ → ℝ) (v : ℝ) (mean : Tendsto m atTop (𝓝 v))
    (eq : ∀ n,err n=s n-2*v*m n+v^2) :
    Tendsto err atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 (v^2)) := by
  constructor
  · intro e
    have h := (e.add (mean.const_mul (2*v))).sub_const (v^2)
    rw [show (0:ℝ)+2*v*v-v^2=v^2 by ring] at h
    refine h.congr' (.of_forall fun n => ?_)
    change err n+2*v*m n-v^2=s n
    rw [eq]; ring
  · intro t
    exact (GTAll.SeedTrials.second_moment_limit m s v mean t).congr' (.of_forall fun n => (eq n).symm)

end GTAll.ERCenter
