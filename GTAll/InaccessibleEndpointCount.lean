import GTAll.AnnealedBernsteinRank
import GTAll.EndpointCounts

namespace GTAll.ERCenter
open Finset Set MeasureTheory ProbabilityTheory GTAll.Rows GTAll.Marks GTAll.Endpoints
open Classical

/-- One-sided Hoeffding bound in the project's exact binomial counting law. -/
theorem binomial_count_upper_hoeffding (I : Type*) [Fintype I] [Nonempty I]
    (μ : Measure Bool) [IsProbabilityMeasure μ] {e : ℝ} (ep : 0<e) :
    (binomLaw I μ).real {k : ℕ | e≤(k:ℝ)-(Fintype.card I:ℝ)*μ.real {true}}≤
      Real.exp (-2*e^2/(Fintype.card I:ℝ)) := by
  let cnt (x : I → Bool) := (univ.filter (fun i => x i=true)).card
  have count (x : I → Bool) : countTrue (fun (_ : I) (b : Bool) => b) x=(cnt x:ℝ) := by
    simp [countTrue,cnt,←sum_filter]
  have mean : expectedCount (fun _ : I => μ) (fun _ b => b)=(Fintype.card I:ℝ)*μ.real {true} := by
    simp [expectedCount,nsmul_eq_mul]
  change ((Measure.pi (fun _ : I => μ)).map cnt).real _≤_
  rw [map_measureReal_apply (measurable_of_countable cnt) MeasurableSet.of_discrete]
  simpa only [count,mean] using endpoint_upper (fun _ : I => μ)
    (fun _ b => b) (fun _ => measurable_id) ep

/-- At a deterministic test rank with latent mean at most 0.12n and
S.card+0.15n≤t, both the upper-tail error and the physical continuation
probability are bounded by the printed exp(-0.0018n). -/
theorem inaccessible_endpoint_finite_test (n t : ℕ) (S : Finset (Fin n))
    [Nonempty {i : Fin n // i∉S}] (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hn : 0<n) (test : (S.card:ℝ)+3*n/20≤t)
    (mean : (Fintype.card {i : Fin n // i∉S}:ℝ)*bin (μ.real {true}) t (thresholdCDF ν)≤3*n/25) :
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    let X (w : (Fin n → ℕ) × Innovations n (Fin n)) := lastingCount S w.1 (fullTape S w.1 w.2) t
    P.real {w | 3*(n:ℝ)/20≤(X w:ℝ)}≤Real.exp (-(9*(n:ℝ)/5000)) ∧
      P.real {w | t<(GTAll.closure (graph w.2.1) w.1 S).card}≤Real.exp (-(9*(n:ℝ)/5000)) := by
  intro P X
  let b := hitLaw t t ν μ
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let I := {i : Fin n // i∉S}
  let m : ℝ := Fintype.card I
  haveI : IsProbabilityMeasure (binomLaw I b) := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have mp : 0<m := by dsimp [m,I]; exact_mod_cast Fintype.card_pos
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have mn : m≤n := by
    dsimp [m,I]
    exact_mod_cast (Fintype.card_subtype_le (fun i : Fin n => i∉S)).trans_eq (Fintype.card_fin n)
  let e := 3*(n:ℝ)/100
  have ep : 0<e := by dsimp [e]; positivity
  have xm : Measurable X := by
    let f := fun w : (Fin n → ℕ) × Innovations n (Fin n) => (w.1,prefixTape t (fullTape S w.1 w.2))
    have mf : Measurable f := measurable_fst.prodMk ((prefix_measurable t).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun w => nonseedCount S w.1 w.2 t)).comp mf
  let hit := {k : ℕ | 3*(n:ℝ)/20≤(k:ℝ)}
  have law : P.map X=binomLaw I b := full_count_law S ν μ t
  have tail : P.real (X ⁻¹' hit)≤Real.exp (-(9*(n:ℝ)/5000)) := by
    rw [←map_measureReal_apply xm MeasurableSet.of_discrete,law]
    have q : b.real {true}=bin (μ.real {true}) t (thresholdCDF ν) := threshold_crossing_real t ν μ
    apply (measureReal_mono (s₂:={k : ℕ | e≤(k:ℝ)-m*b.real {true}}) ?_).trans ((binomial_count_upper_hoeffding I b ep).trans ?_)
    · intro k hk
      change 3*(n:ℝ)/20≤(k:ℝ) at hk
      change e≤(k:ℝ)-m*b.real {true}
      rw [q]
      change m*bin (μ.real {true}) t (thresholdCDF ν)≤3*(n:ℝ)/25 at mean
      dsimp [e]; linarith only [hk,mean]
    · apply Real.exp_le_exp.mpr
      change -2*e^2/m≤_
      apply (div_le_iff₀ mp).mpr
      dsimp only [e]
      nlinarith only [mul_nonneg np.le (sub_nonneg.mpr mn)]
  refine ⟨tail,(measureReal_mono ?_).trans tail⟩
  intro w hw
  have live := (full_extinction (n:=n) (by simp) S w.1 w.2).2 t hw
  have pos : (0:ℝ)<(S.card:ℝ)+(X w:ℝ)-t := by exact_mod_cast live
  change 3*(n:ℝ)/20≤(X w:ℝ)
  linarith only [pos,test]
end GTAll.ERCenter
