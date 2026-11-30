import GTAll.ClockLaw
import Mathlib.MeasureTheory.Integral.Prod

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory GTAll.Rows GTAll.ERCenter Finset Set

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def seeds (a : ℕ) (ha : a≤Fintype.card V) [MeasurableSpace (Finset V)] :=
  (PMF.uniformOfFinset (seedOptions (V:=V) a) (seed_nonempty a ha)).toMeasure

instance (a : ℕ) (ha : a≤Fintype.card V) [MeasurableSpace (Finset V)] :
    IsProbabilityMeasure (seeds a ha) := by unfold seeds; infer_instance

theorem uniform_seed_marginal [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]
    (a : ℕ) (ha : a≤Fintype.card V) (i : V) :
    (seeds a ha).real {S | i∈S}=a/(Fintype.card V:ℝ) := by
  rw [measureReal_def,seeds,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast]
  rw [←seed_probability a ha i]
  congr 3
  ext S; simp

/-- Exact integration of independent sampling without replacement, with arbitrary row data. -/
theorem unseeded_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (Finset V)] [DiscreteMeasurableSpace (Finset V)]
    (a : ℕ) (ha : a≤Fintype.card V) (Y : V → Ω → ℝ) (hY : ∀ i,Integrable (Y i) P) :
    (∫ w : Finset V × Ω,∑ i,if i∉w.1 then Y i w.2 else 0 ∂(seeds a ha).prod P)=
      (1-a/(Fintype.card V:ℝ))*∑ i,∫ w,Y i w ∂P := by
  let θ := seeds a ha
  let u (i : V) (S : Finset V) : ℝ := if i∉S then 1 else 0
  have indicator (i : V) : (∫ S,u i S ∂θ)=1-a/(Fintype.card V:ℝ) := by
    have eq : u i={S : Finset V | i∉S}.indicator (fun _ => (1:ℝ)) := by
      funext S; by_cases h : i∈S <;> simp [u,Set.indicator_apply,h]
    rw [eq,integral_indicator MeasurableSet.of_discrete,setIntegral_const]
    change θ.real {S | i∉S} • (1:ℝ)=_
    rw [show {S : Finset V | i∉S}={S | i∈S}ᶜ by rfl,measureReal_compl MeasurableSet.of_discrete]
    simpa [θ,smul_eq_mul] using congrArg (fun x : ℝ => 1-x) (uniform_seed_marginal a ha i)
  have eq (i : V) (w : Finset V × Ω) : (if i∉w.1 then Y i w.2 else 0)=u i w.1*Y i w.2 := by
    by_cases h : i∈w.1 <;> simp [u,h]
  simp_rw [eq]
  rw [integral_finset_sum univ (fun i _ => Integrable.mul_prod (Integrable.of_finite (f:=u i)) (hY i)),mul_sum]
  apply sum_congr rfl; intro i _
  rw [integral_prod_mul,indicator]

noncomputable def vertexResponse (degree : V → ℕ) (g : V → ℕ → ℝ) (z : ℝ) :=
  (∑ i,(degree i : ℝ)*bin z (degree i-1) (g i))/(∑ i,(degree i : ℝ))

omit [DecidableEq V] in
/-- The drift identity in physical clock time, allowing different thresholds at every vertex. -/
theorem expected_drift (degree : V → ℕ) (g : V → ℕ → ℝ) (α u : ℝ)
    (nonempty : 0<∑ i,(degree i:ℝ)) :
    let z := hitProb u
    let M := ∑ i,(degree i : ℝ)
    let F := vertexResponse degree g z
    let expected := (1-α)*∑ i,bin z (degree i) (fun k => ((degree i:ℝ)-k)*(1-g i k))
    expected=(1-α)*M*(1-z)*(1-F) ∧
      M*Real.exp (-2*u)-expected=M*(1-z)*(α+(1-α)*F-z) := by
  dsimp only
  let z := hitProb u
  let M := ∑ i,(degree i:ℝ)
  let total := ∑ i,(degree i:ℝ)*bin z (degree i-1) (g i)
  have point (i : V) : bin z (degree i) (fun k => ((degree i:ℝ)-k)*(1-g i k))=
      (1-z)*((degree i:ℝ)-(degree i:ℝ)*bin z (degree i-1) (g i)) := by rw [weighted_failures]; ring
  have exp : Real.exp (-2*u)=(1-z)^2 := by
    dsimp [z,hitProb]; rw [show -2*u=(-u)+(-u) by ring,Real.exp_add]; ring
  change (1-α)*(∑ i,bin z (degree i) (fun k => ((degree i:ℝ)-k)*(1-g i k)))=
    (1-α)*M*(1-z)*(1-total/M) ∧
    M*Real.exp (-2*u)-(1-α)*(∑ i,bin z (degree i) (fun k => ((degree i:ℝ)-k)*(1-g i k)))=M*(1-z)*(α+(1-α)*(total/M)-z)
  simp_rw [point,←mul_sum,sum_sub_distrib]
  change (1-α)*((1-z)*(M-total))=(1-α)*M*(1-z)*(1-total/M) ∧
    M*Real.exp (-2*u)-(1-α)*((1-z)*(M-total))=M*(1-z)*(α+(1-α)*(total/M)-z)
  rw [exp]; have mn : M≠0 := nonempty.ne'
  constructor <;> field_simp <;> ring

end GTAll.Clocks
