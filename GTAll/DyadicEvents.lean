import GTAll.PassageEvents

namespace GTAll.ERFixedMargin
open Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.Rows GTAll.ERCenter

set_option autoImplicit false

/-- A finite tiling by doubling, with the number of tiles chosen from the two
    endpoints and independent of the sample. No logarithmic loss enters a sum. -/
theorem finite_doubling {s β : ℝ} (s0 : 0<s) :
    ∃ J : ℕ,∀ y∈Set.Icc s β,∃ j<J,s*2^j≤y ∧ y<s*2^(j+1) := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (β/s) (by norm_num : (1:ℝ)<2)
  refine ⟨J,?_⟩
  intro y hy
  let indices := (range (J+1)).filter (fun j => s*2^j≤y)
  have non : indices.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using hy.1⟩⟩
  let j := indices.max' non
  have atj := mem_filter.mp (show j∈indices from max'_mem _ _)
  have jJ : j≤J := by have h := mem_range.mp atj.1; omega
  have over := (div_lt_iff₀ s0).mp hJ
  have less : j<J := by
    by_contra! reverse
    have eq : j=J := by omega
    have smaller := atj.2; rw [eq] at smaller; nlinarith only [smaller,hy.2,over]
  refine ⟨j,less,atj.2,?_⟩
  apply lt_of_not_ge; intro h
  have next : j+1∈indices := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have contradict := le_max' indices (j+1) next
  change j+1≤j at contradict; omega

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem er_parameter_rank_bound (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d N : ℝ} (dn : 0<d) (nn : 0<N)
    (positive : thresholdCDF ν 0=0) (one : thresholdCDF ν 1≤1/d) (rate : μ.real {true}=d/N)
    (t : ℕ) {s : ℝ} (time : (t:ℝ)≤N*s) :
    erParameter ν μ t≤s+d^2*s^2/2 := by
  have a := parameter_envelope t ν μ positive
  rw [rate] at a
  have pos : 0≤(t:ℝ)*(d/N) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg dn.le nn.le)
  have h : (t:ℝ)*(d/N)≤d*s := by
    convert mul_le_mul_of_nonneg_right time (div_nonneg dn.le nn.le) using 1; field_simp; ring
  have b := mul_le_mul one h pos (one_div_nonneg.mpr dn.le)
  have bin := pow_le_pow_left₀ pos h 2
  have norm : 1/d*(d*s)=s := by field_simp
  rw [norm] at b
  nlinarith only [a,b,bin]

theorem dyadic_probability (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {d L ρ : ℝ} (dp : 0<d) (Lp : 0<L) (rp : 0<ρ)
    (zero : thresholdCDF ν 0=0) (one : thresholdCDF ν 1≤1/d) (rate : μ.real {true}=d/(Fintype.card V:ℝ))
    (J : ℕ) :
    let N := (Fintype.card V:ℝ)
    let step := fun j : ℕ => L/d^3*2^j
    let E := fun j : ℕ => {w : (V → ℕ) × Innovations m V | ∃ k≤⌊N*(2*step j)⌋₊,ρ*N*d^2*(step j)^2< |centeredCount S ν μ k w|}
    ((Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)).real (⋃ j : Fin J,E j)≤
      32/ρ^2*((8/7)*d^5/(N*L^3)+(4/3)*d^4/(N*L^2)) := by
  classical
  let N := (Fintype.card V:ℝ)
  let s := fun j : ℕ => L/d^3*2^j
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)
  let E := fun j : ℕ => {w : (V → ℕ) × Innovations m V | ∃ k≤⌊N*(2*s j)⌋₊,ρ*N*d^2*(s j)^2< |centeredCount S ν μ k w|}
  have Np : 0<N := by dsimp [N]; positivity
  have sp (j) : 0<s j := by dsimp [s]; positivity
  have bound (j) : P.real (E j)≤32/ρ^2*(1/(N*d^4*(s j)^3)+1/(N*d^2*(s j)^2)) := by
    have x := sp j
    have e : 0<ρ*N*d^2*(s j)^2 := by positivity
    have H := (er_empirical_maximal (n:=m) S ν μ ⌊N*(2*s j)⌋₊ e).1
    have q := er_parameter_rank_bound ν μ dp Np zero one rate ⌊N*(2*s j)⌋₊ (Nat.floor_le (by positivity))
    apply H.trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by positivity : 0≤16*N)) (sq_nonneg _)).trans_eq
    field_simp; ring
  change P.real (⋃ j : Fin J,E j)≤_
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (fun j _ => bound (j : Fin J).val)).trans
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun j => 1/(N*d^4*(s j)^3)+1/(N*d^2*(s j)^2))]
  exact mul_le_mul_of_nonneg_left (dyadic_budget Np dp Lp J) (by positivity)

end GTAll.ERFixedMargin
