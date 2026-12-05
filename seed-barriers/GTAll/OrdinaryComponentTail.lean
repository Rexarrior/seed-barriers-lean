import GTAll.OrdinaryExplorationLaw
import GTAll.BernsteinAbsolute

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem mark_count_bernstein {I : Type*} [Fintype I] (μ : Measure Bool) [IsProbabilityMeasure μ]
    {e : ℝ} (ep : 0<e) :
    let m : ℝ := Fintype.card I
    let p := μ.real {true}
    (Measure.pi (fun _ : I => μ)).real {x | e≤|((univ.filter (fun a => x a=true)).card:ℝ)-m*p|}≤
      2*Real.exp (-(e^2)/(2*(m*p+e/3))) := by
  let f (b : Bool) : ℝ := if b=true then 1 else 0
  let p := μ.real {true}
  have eq : f=({true} : Set Bool).indicator (fun _ => (1:ℝ)) := by funext b; cases b <;> simp [f,Set.indicator_apply]
  have mean : (∫ b,f b ∂μ)=p := by rw [eq,integral_indicator (measurableSet_singleton _),setIntegral_const]; simp [p]
  have sq : (f^2)=f := by funext b; cases b <;> norm_num [f]
  have lp : MemLp f 2 μ := MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable 1
    (.of_forall (fun b => by cases b <;> norm_num [f]))
  have variance : ProbabilityTheory.variance f μ≤p := by rw [variance_def' lp,sq,mean]; exact sub_le_self _ (sq_nonneg _)
  have V : (∑ _i : I,ProbabilityTheory.variance f μ)≤(Fintype.card I:ℝ)*p := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s:=(univ : Finset I)) (fun _ _ => variance))
  have b := GTAll.Concentration.centered_product_bernstein (fun _ : I => μ)
    (fun _ => f) (fun _ => measurable_of_countable f) (B:=1) zero_lt_one
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) ep (fun _ b => by cases b <;> norm_num [f]) V
  have number (x : I → Bool) : (∑ i,f (x i))=((univ.filter (fun i => x i=true)).card:ℝ) := by simp [f,←sum_filter]
  simpa only [number,mean,sum_const,card_univ,nsmul_eq_mul,one_mul] using b

/-- A single rooted component exceeds k vertices with probability at
    most 2 exp(-k delta^2/2), for delta=1-mp>0. -/
theorem root_component_tail (n k : ℕ) (room : Fintype.card V≤n) (bound : k≤n) (hk : 0<k) (u : V)
    (μ : Measure Bool) [IsProbabilityMeasure μ] (subcrit : Fintype.card V*μ.real {true}<1) :
    (Measure.pi (fun _ : Address n V => μ)).real {b | k<(univ.filter (fun v => (graph b).Reachable u v)).card}≤
      2*Real.exp (-((k:ℝ)*(1-Fintype.card V*μ.real {true})^2/2)) := by
  let P := Measure.pi (fun _ : Fin k × V => μ)
  let p := μ.real {true}
  let m : ℝ := Fintype.card V
  let δ := 1-m*p
  have dp : 0<δ := sub_pos.mpr subcrit
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have e : 0<(k:ℝ)*δ := mul_pos kp dp
  have raw := mark_count_bernstein (I:=Fin k × V) μ e
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at raw
  have sub : {x : Fin k × V → Bool | k≤(univ.filter (fun i => x i=true)).card} ⊆
      {x | (k:ℝ)*δ≤|((univ.filter (fun i => x i=true)).card:ℝ)-k*m*p|} := by
    intro x h
    have l : (k:ℝ)≤((univ.filter (fun i => x i=true)).card:ℝ) := by exact_mod_cast h
    change (k:ℝ)*δ≤|((univ.filter (fun i => x i=true)).card:ℝ)-k*m*p|
    apply le_trans _ (le_abs_self _)
    dsimp only [δ]; linarith only [l]
  have den : 0<2*((k:ℝ)*m*p+k*δ/3) := by
    have mp : 0≤m*p := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    have nonneg : 0≤(k:ℝ)*m*p := by rw [mul_assoc]; positivity
    positivity
  have small : 2*((k:ℝ)*m*p+k*δ/3)≤2*k := by dsimp [δ] at *; nlinarith [mul_pos kp (sub_pos.mpr subcrit)]
  have ratio : (k:ℝ)*δ^2/2≤(k*δ)^2/(2*(k*m*p+k*δ/3)) := by
    apply (le_div_iff₀ den).mpr
    exact (mul_le_mul_of_nonneg_left small (by positivity)).trans_eq (by ring)
  exact (ordinary_component_binomial_tail n k room bound u μ).trans ((measureReal_mono (μ:=P) sub).trans
    (raw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg ratio)) (by norm_num))))

end GTAll.Quenched
