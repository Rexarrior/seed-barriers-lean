import GTAll.QueueOriginalCenteredColumn
import GTAll.ExactColumnMean
import GTAll.HitPolynomial

namespace GTAll.Quenched
open MeasureTheory Finset GTAll.Revealment GTAll.Path
open Classical

/-- Seeding only enlarges component mass on the same completed columns. -/
theorem all_unseeded_mass_le {C : Type*} [Fintype C] [DecidableEq C] (z : C → ℕ) (S : Finset C)
    (f h : ℕ) (U : ∀ c,Bits (Fin f × Fin (z c))) : ordinaryMass z ∅ f U h≤ordinaryMass z S f U h := by
  apply sum_le_sum
  intro c _
  by_cases hit : columnTime f (z c) (U c)≤h
  · simp [hit]
  · simp [hit]

/-- Lower bound on the true expectation, retaining the complete second
and third component sums with the manuscript's factor one half. -/
theorem all_unseeded_column_mean {C : Type*} [Fintype C] [DecidableEq C] (z : C → ℕ)
    (f h : ℕ) (room : h≤f) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let Q := Measure.pi (fun c => cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
    p*h*(∑ c,(z c:ℝ)^2)-(p*h)^2*(∑ c,(z c:ℝ)^3)/2 ≤
      ∫ U,(ordinaryMass z ∅ f U h:ℝ) ∂Q := by
  intro Q
  have mean := exact_column_mean f h room z ∅ hp h1
  simp only [Finset.not_mem_empty, false_or,if_false] at mean
  have eq : (∫ U,(ordinaryMass z ∅ f U h:ℝ) ∂Q)=∑ c,(z c:ℝ)*(1-(1-p)^(h*z c)) := by
    simpa only [ordinaryMass,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Finset.not_mem_empty,false_or] using mean
  rw [eq,show (p*h)^2*(∑ c,(z c:ℝ)^3)/2=((p*h)^2/2)*(∑ c,(z c:ℝ)^3) by ring,
    mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro c _
  have lo := (hit_polynomial hp.le h1.le (h*z c)).2.1
  rw [Nat.cast_mul] at lo
  have pos := mul_nonneg (mul_nonneg (Nat.cast_nonneg h) (sq_nonneg (z c:ℝ))) (sq_nonneg p)
  nlinarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (z c)),pos]

/-- Lower-tail price on the original completed columns. Testing whether
the process passes may be done after bounding this unconditional event. -/
theorem all_unseeded_terminal_lower_tail {C : Type*} [Fintype C] [DecidableEq C] (z : C → ℕ)
    (S : Finset C) (f : ℕ) {p e M : ℝ} (hp : 0<p) (h1 : p<1) (ep : 0<e)
    (drift : M+e≤p*f*(∑ c,(z c:ℝ)^2)-(p*f)^2*(∑ c,(z c:ℝ)^3)/2) :
    let Q := Measure.pi (fun c => cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
    Q.real {U | (ordinaryMass z S f U f:ℝ)≤M}≤16*p*f*(∑ c,(z c:ℝ)^3)/e^2 := by
  intro Q
  let X (U : ∀ c,Bits (Fin f × Fin (z c))) (t : ℕ) := (ordinaryMass z ∅ f U t:ℝ)
  let Z U t := X U t-∫ W,X W t ∂Q
  let D U := running (fun t => Z U t-Z U 0) f
  let E := {U | (ordinaryMass z S f U f:ℝ)≤M}
  have zero (U) : X U 0=0 := by
    have no c : ¬columnTime f (z c) (U c)≤0 :=
      not_le_of_gt ((column_no_hit_iff f _ 0 (Nat.zero_le _) _).mpr (fun i => Fin.elim0 i))
    simp [X,ordinaryMass,no]
  have mean := all_unseeded_column_mean z f f le_rfl hp h1
  have lm := drift.trans mean
  have large (U) (hu : U∈E) : e≤D U := by
    have xl : X U f≤M := (Nat.cast_le.mpr (all_unseeded_mass_le z S f f U)).trans hu
    have price := le_running (fun t => Z U t-Z U 0) (le_refl f)
    apply le_trans _ price
    have z0 : Z U 0=0 := by simp [Z,zero]
    change e≤|Z U f-Z U 0|
    rw [z0,sub_zero]
    apply le_trans _ (neg_le_abs (Z U f))
    change e≤ -(X U f-∫ W,X W f ∂Q)
    linarith only [xl,lm]
  have moment := column_modulus f z ∅ 0 f (by omega) hp h1
  have m : (∫ U,(D U)^2 ∂Q)≤16*p*f*∑ c,(z c:ℝ)^3 := by
    simpa only [D,Z,X,ordinaryMass,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.zero_add] using moment
  have point (U) : E.indicator (fun _ => e^2) U≤(D U)^2 := by
    by_cases yes : U∈E
    · rw [Set.indicator_of_mem yes]; exact pow_le_pow_left₀ ep.le (large U yes) 2
    · rw [Set.indicator_of_not_mem yes]; exact sq_nonneg _
  have pay := integral_mono (μ:=Q) Integrable.of_finite Integrable.of_finite point
  rw [integral_indicator E.to_countable.measurableSet,setIntegral_const,smul_eq_mul] at pay
  exact (le_div_iff₀ (sq_pos_of_pos ep)).mpr (pay.trans m)

end GTAll.Quenched
