import GTAll.TypedCoefficients
namespace GTAll.TypedMargin
open Finset Set MeasureTheory GTAll.Prescribed GTAll.ERCenter
open Classical

/-- The covariance in the paper under uniform label selection followed by
that label's actual threshold law, expressed as its centered-product integral.
The independent threshold laws may have arbitrary positive support. -/
theorem typed_deficit_empirical_covariance {V : Type*} [Fintype V] [Nonempty V]
    (deg : V → ℕ) (d : ℝ) (ν : V → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] (positive : ∀ i,(ν i).real {0}=0) :
    let f (i : V) := ((deg i).descFactorial 2:ℝ)
    let q (i : V) := (ν i).real {1}
    let mf := mean f
    let mq := mean q
    let cov := mean (fun i => ∫ r : ℕ,(f i-mf)*((if r=1 then 1 else 0)-mq) ∂ν i)
    typedB deg d (fun i => thresholdCDF (ν i))=1-(mf*mq+cov)/d := by
  intro f q mf mq cov
  have prob (i : V) : (∫ r : ℕ,(if r=1 then (1:ℝ) else 0) ∂ν i)=q i := by
    simpa only [Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,q] using (integral_indicator_one (μ:=ν i) (measurableSet_singleton 1))
  have ii (i : V) : Integrable (fun r : ℕ => if r=1 then (1:ℝ) else 0) (ν i) := by
    have eq : (fun r : ℕ => if r=1 then (1:ℝ) else 0)=({1}:Set ℕ).indicator (fun _ => 1) := by
      funext r
      simp only [Set.indicator_apply,Set.mem_singleton_iff]
    rw [eq]
    exact (integrable_const (1:ℝ)).indicator (measurableSet_singleton 1)
  have row i : (∫ r : ℕ,(f i-mf)*((if r=1 then 1 else 0)-mq) ∂ν i)=(f i-mf)*(q i-mq) := by
    rw [integral_const_mul,integral_sub (ii i) (integrable_const mq),prob,integral_const]
    simp
  change typedB deg d (fun i => thresholdCDF (ν i))=1-(mf*mq+mean (fun i => ∫ r : ℕ,(f i-mf)*((if r=1 then 1 else 0)-mq) ∂ν i))/d
  simp_rw [row]
  rw [(weighted_atoms deg d ν positive).1]
  let N := (Fintype.card V:ℝ)
  have nn : N≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have covid : mean (fun i => (f i-mf)*(q i-mq))=mean (fun i => f i*q i)-mf*mq := by
    simp only [mean]
    simp_rw [sub_mul,mul_sub]
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
    dsimp only [mf,mq,mean]
    field_simp [show (Fintype.card V:ℝ)≠0 from nn]
    ring
  rw [covid]
  dsimp only [mean,f,q]
  ring
end GTAll.TypedMargin
