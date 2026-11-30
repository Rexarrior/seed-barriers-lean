import GTAll.OrdinarySecondMomentScale
import GTAll.OrdinaryAllRootMoments

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Explicit relative second root moment, hence the leading coefficient 1
in the third power sum. All terms come from the same original graph.
The additional smallness p≤δ³ follows eventually in the manuscript regime. -/
theorem sharp_original_root_square (u : V) (room : Fintype.card V≤n) (μ : Measure Bool)
    [IsProbabilityMeasure μ] (sub : (Fintype.card V:ℝ)*μ.real {true}<1)
    (tiny : μ.real {true}≤(1-(Fintype.card V:ℝ)*μ.real {true})^3) :
    let p := μ.real {true}
    let δ := 1-(Fintype.card V:ℝ)*p
    let P := Measure.pi (fun _ : Address n V => μ)
    0≤1-δ^3*(∫ b,(ordinaryRootSize (graph b) u:ℝ)^2 ∂P) ∧
      1-δ^3*(∫ b,(ordinaryRootSize (graph b) u:ℝ)^2 ∂P)≤3461*(p/δ^3) := by
  let p := μ.real {true}
  let m : ℝ := Fintype.card V
  let δ := 1-m*p
  let P := Measure.pi (fun _ : Address n V => μ)
  let T (b : Address n V → Bool) : ℝ := ordinaryRootSize (graph b) u
  let A (b : Address n V → Bool) := ∑ a,rootOpportunity u (latent {u} (fun _ => 1) b) a
  let z (j : ℕ) := ∫ b,(T b)^j ∂P
  have pn : 0≤p := measureReal_nonneg
  have p1 : p≤1 := measureReal_le_one
  have dp : 0<δ := sub_pos.mpr sub
  have d1 : δ≤1 := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) pn)
  have tn (b) : 0≤T b := Nat.cast_nonneg _
  have balance := original_root_second_identity u room μ
  have an (b) : 0≤A b := (balance.1 b).1
  have a2 (b) : A b≤(T b)^2 := (balance.1 b).2
  have identity := balance.2
  change δ^2*z 2+2*δ*p*(∫ b,T b*A b ∂P)+p^2*(∫ b,(A b)^2 ∂P)=
    1+p*(1-p)*(m*(∫ b,T b ∂P)-(∫ b,A b ∂P)) at identity
  have raw := physical_susceptibility_gap u room μ sub
  have replace (b : Address n V → Bool) : ((closure (graph b) (fun _ => 1) {u}).card:ℝ)=T b := by
    rw [threshold_one_component]; dsimp only [T]; apply congrArg Nat.cast; unfold ordinaryRootSize
    apply congrArg Finset.card; ext v; simp only [mem_filter,mem_univ,true_and]
  simp only [replace] at raw
  change 0≤1/δ-(∫ b,T b ∂P) ∧ 1/δ-(∫ b,T b ∂P)≤2*p/δ^4 ∧ z 2≤2/δ^3 at raw
  let x := δ*(∫ b,T b ∂P)
  have x1 : x≤1 := by
    apply (le_div_iff₀' dp).mp
    linarith only [raw.1]
  have xgap := mul_le_mul_of_nonneg_left raw.2.1 dp.le
  have xgap' : 1-x≤2*(p/δ^3) := by
    dsimp [x]
    convert xgap using 1 <;> (field_simp <;> try ring)
  let RA := δ^3*(∫ b,A b ∂P)
  let RB := δ^5*(∫ b,T b*A b ∂P)
  let RD := δ^7*(∫ b,(A b)^2 ∂P)
  have pay {i : ℕ} (hi : 0 < i) : z i≤(i.factorial:ℝ)*(δ/2)/(δ^2/4)^i := original_root_power_upper n room u μ sub i hi
  have high3 : δ^5*z 3≤192 := by
    have bd := (le_div_iff₀ (by positivity : 0<(δ^2/4)^3)).mp (pay (i:=3) (by decide))
    norm_num [Nat.factorial] at bd
    have cancel : δ*(δ^5*z 3)≤δ*192 := by
      calc _ = 64*(z 3*(δ^2/4)^3) := by ring
           _ ≤ 64*(6*(δ/2)) := mul_le_mul_of_nonneg_left bd (by norm_num)
           _ = _ := by ring
    exact (mul_le_mul_left dp).mp cancel
  have high4 : δ^7*z 4≤3072 := by
    have bd := (le_div_iff₀ (by positivity : 0<(δ^2/4)^4)).mp (pay (i:=4) (by decide))
    norm_num [Nat.factorial] at bd
    have cancel : δ*(δ^7*z 4)≤δ*3072 := by
      calc _ = 256*(z 4*(δ^2/4)^4) := by ring
           _ ≤ 256*(24*(δ/2)) := mul_le_mul_of_nonneg_left bd (by norm_num)
           _ = _ := by ring
    exact (mul_le_mul_left dp).mp cancel
  have ac : RA≤2 := by
    apply (mul_le_mul_of_nonneg_left (integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite a2) (pow_nonneg dp.le 3)).trans
    exact (le_div_iff₀' (pow_pos dp 3)).mp raw.2.2
  have bc : RB≤192 := by
    apply (mul_le_mul_of_nonneg_left (integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite
      (fun b => (mul_le_mul_of_nonneg_left (a2 b) (tn b)).trans_eq (by ring : T b*(T b)^2=(T b)^3))) (pow_nonneg dp.le 5)).trans high3
  have dc : RD≤3072 := by
    apply (mul_le_mul_of_nonneg_left (integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite
      (fun b => (pow_le_pow_left₀ (an b) (a2 b) 2).trans_eq (by ring : ((T b)^2)^2=(T b)^4))) (pow_nonneg dp.le 7)).trans high4
  have scaled : δ^3*z 2=δ+(1-δ)*(1-p)*x-(p/δ^3)*δ*(1-p)*RA-2*(p/δ^3)*RB-(p/δ^3)^2*RD := by
    dsimp only [x,RA,RB,RD]
    rw [show 1-δ=m*p by dsimp [δ]; ring]
    field_simp [dp.ne']
    linear_combination (norm := ring_nf) δ^10*identity
  have result := second_moment_scaled_error dp d1 pn p1 rfl
    ((div_le_one (pow_pos dp 3)).mpr tiny) x1 xgap'
    (mul_nonneg (pow_nonneg dp.le 3) (integral_nonneg an))
    (mul_nonneg (pow_nonneg dp.le 5) (integral_nonneg (fun b => mul_nonneg (tn b) (an b))))
    (mul_nonneg (pow_nonneg dp.le 7) (integral_nonneg (fun b => sq_nonneg (A b)))) ac bc dc scaled
  change 0≤1-δ^3*z 2 ∧ 1-δ^3*z 2≤3461*(p/δ^3)
  exact ⟨result.1,result.2.trans_eq (by ring)⟩

end GTAll.Quenched
