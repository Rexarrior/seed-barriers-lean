import GTAll.PrescribedWindowDyadicStop
import GTAll.DyadicEvents

namespace GTAll.ClockMargins
open MeasureTheory Set Finset Real GTAll.Clocks GTAll.ClockQueue GTAll.Pairing GTAll.Prescribed
local instance unionSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance unionSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- A geometrically decreasing interval price pays the entire closed
time interval, including its possibly truncated final tile. -/
theorem sum_truncated_dyadic_stops {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (τ : Ω → ℝ) (cost : ℝ → ℝ) {h r : ℝ} (hp : 0<h)
    (non : ∀ x,0<x → 0≤cost x) (shrink : ∀ x,0<x → cost (2*x)≤cost x/2)
    (price : ∀ x∈Icc h r,P.real {z | τ z∈Icc x (min (2*x) r)}≤cost x) :
    P.real {z | τ z∈Icc h r}≤2*cost h := by
  obtain ⟨J,cover⟩ := GTAll.ERFixedMargin.finite_doubling (β:=r) hp
  let t (j : ℕ) := h*2^j
  let E (j : Fin J) := {z | τ z∈Icc (t j) (min (2*t j) r)}
  have tp j : 0<t j := mul_pos hp (pow_pos (by norm_num) j)
  have times j : t (j+1)=2*t j := by dsimp only [t]; rw [pow_succ]; ring
  have tail j : cost (t j)≤cost h*(1/2)^j := by
    induction j with
    | zero => simp [t]
    | succ j ih =>
      rw [times,pow_succ]
      exact (shrink _ (tp j)).trans (by linarith only [ih])
  have inside : {z | τ z∈Icc h r}⊆⋃ j : Fin J,E j := by
    intro z hz
    obtain ⟨j,jJ,lo,hi⟩ := cover (τ z) hz
    apply mem_iUnion.mpr
    refine ⟨⟨j,jJ⟩,lo,le_min ?_ hz.2⟩
    exact hi.le.trans_eq (times j)
  have each (j : Fin J) : P.real (E j)≤cost h*(1/2)^(j:ℕ) := by
    by_cases top : t j≤r
    · exact (price _ ⟨le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2)),top⟩).trans (tail j)
    · have empty : E j=∅ := Set.eq_empty_iff_forall_not_mem.mpr fun z hz => top (hz.1.trans (hz.2.trans (min_le_right _ _)))
      rw [empty,measureReal_empty]; exact mul_nonneg (non h hp) (pow_nonneg (by norm_num) _)
  apply (measureReal_mono inside).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  apply (sum_le_sum (fun j _ => each j)).trans
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun j => (1/2:ℝ)^j)]
  have total := sum_le_hasSum (range J) (fun j _ => pow_nonneg (by norm_num : (0:ℝ)≤1/2) j)
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
  norm_num at total
  simpa only [mul_comm (cost h)] using mul_le_mul_of_nonneg_left total (non h hp)

/-- Summed physical stop bound up to any early comparison time on the
true margin interval. The bound depends on the first time only and
preserves all four terms, including the degree-class sampling error. -/
theorem original_dyadic_stop_union {n k : ℕ} [Nonempty (Fin (endCount k))] (j : Fin n → ℕ)
    (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (jp : ∀ i,0<j i)
    {h r U d K c : ℝ} (np : 0<n) (dp : 0<d) (kp : 0<K) (cp : 0<c) (hp : 0<h)
    (early : 16*r≤1/2) (cap : ∀ i,(j i:ℝ)≤2*d) (avg : mean (fun i => (j i:ℝ))=d)
    (thin : ν.real {1}*d≤1) (ru : r≤U)
    (margin : ∀ u∈Icc h r,c*n*d*K*u^2≤testDrift (k:=k) j (fun _ => ν) a u) :
    let P := inputLaw j (fun _ => ν) a ha
    let C := 2*exponentialSquarePrice*(16*exp (4*U))^2
    P.real {s | stopped idx s∈Icc h r} ≤
      2*((9/c^2)*(2*C+4358160)*((1+d⁻¹)/(n*K^2*h^3)+d^2/(n*K^2*h^2)+
        (Finset.univ.image j).card*a/((n:ℝ)^2*K^2*h^4)+1/((n:ℝ)^2*d^2*K^2*h^4))) := by
  intro P C
  let A := (9/c^2)*(2*C+4358160)
  let price (x : ℝ) := A*((1+d⁻¹)/(n*K^2*x^3)+d^2/(n*K^2*x^2)+
    (Finset.univ.image j).card*a/((n:ℝ)^2*K^2*x^4)+1/((n:ℝ)^2*d^2*K^2*x^4))
  have ep : 0≤exponentialSquarePrice := by
    unfold exponentialSquarePrice
    have e := tsum_nonneg (fun j : ℕ => show 0≤((j:ℝ)^2+1)*Real.exp (-1)^j by positivity)
    linarith
  have Ap : 0≤A := by dsimp only [A,C]; positivity
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have non x (xp : 0<x) : 0≤price x := by dsimp only [price]; positivity
  have shrink x (xp : 0<x) : price (2*x)≤price x/2 := by
    dsimp only [price]
    conv_rhs => rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ Ap
    have term (v b : ℝ) (e : ℕ) (vn : 0≤v) (bp : 0<b) (ee : 1≤e) :
        v/(b*(2*x)^e)≤(v/(b*x^e))/2 := by
      have two := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ee
      rw [pow_one] at two
      rw [mul_pow,show b*((2:ℝ)^e*x^e)=(b*x^e)*2^e by ring,←div_div]
      exact div_le_div_of_nonneg_left (div_nonneg vn (mul_nonneg bp.le (pow_nonneg xp.le _))) (by norm_num) two
    linarith only [term (1+d⁻¹) (n*K^2) 3 (by positivity) (by positivity) (by decide),
      term (d^2) (n*K^2) 2 (sq_nonneg _) (by positivity) (by decide),
      term ((Finset.univ.image j).card*a) ((n:ℝ)^2*K^2) 4 (by positivity) (by positivity) (by decide),
      term 1 ((n:ℝ)^2*d^2*K^2) 4 zero_le_one (by positivity) (by decide)]
  apply sum_truncated_dyadic_stops P (stopped idx) price hp non shrink
  intro x hx
  have xp := hp.trans_le hx.1
  exact original_dyadic_stop_price j idx ν zero a ha ap jp np dp kp cp xp
    ((mul_le_mul_of_nonneg_left hx.2 (by norm_num : (0:ℝ)≤16)).trans early) cap avg thin
    (le_min (by linarith only [xp]) hx.2) (min_le_left _ _) ((min_le_right _ _).trans ru)
    (fun u hu => margin u ⟨hx.1.trans hu.1,hu.2.trans (min_le_right _ _)⟩)
end GTAll.ClockMargins
